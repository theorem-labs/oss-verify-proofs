(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6_5p () := KReplay.lz_vm "#$l|C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!t-h9!t-&Lz;block!t%'C!t%U4D17b3D6P!sz$Kit6p2DI!sod6Apip8DEFL_K6p!su_8!su$_1p4FR64!sph5HREGS!xx25Logic2eq00C8!whUPropExec4getrK!zFD!{[>1Z!{T/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!w0_!{f$BlkApi6p7bs_codeC!uJ73notK!{w|2!xR83and00C56Stdlib6ZArith6BinInt1Z2le!wc@1C!#3#q<cs_avail_out!t's7ds_strm!ue>t!sB<3pow!ybY7BitsLib2BR!y_[2DP5DPImg5psegs!#52iFd!ud=mul!wEs>ds_lit_bufsize!u;jRZ!tvs9ds_window!z?wprev!s~wheadI!}b?0!vFx_!x9Z!~dAds_hash!t'$!#::9x00I!#::T6CatSim6msteps!#:}amkst!{+_6Segs6p7s6p_romC<!sq]!#=f%5p3FXG4Walk6bst_pc!s{vs!#:D}4!#6aX8DSLayout6p_strm!#FX;4bool00!t4Y9!#>S$Tac6reg_inK!t5<list!#@I3!sF31K!tuA2!#9f`6BR_out!vpb;dsl_scalars!sqb:dsl_arrays!#38e9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!v8$ing_bufK!#PIB2!uq`5cell!x<c8p!#=]%!t{<3na!}\?!sE$!#Faf6ZIface7arr_len!sxrget!#64dprev!slehea!zn[Z!#3v&z!#3vc!sq'9zsl_input!#O#k8zsl_outA!#F<h6RZmisc!ssi3CST!u_l5rod!#WS`!tg-GDo!#K0<sub!{wm3arr!#Edr8cs!y\&!u:<ad!#Ma<6of_natC!#60;length!u+s:cs_out_rev!#Vl76eq_ind!xPi<region_fact!}lc6zp!#@E]!sl'5zp_in!uTi9dsh_flush!svi8!#=o$_iC4!yJ&9micromega;ZifyClasses;rew_iff!x27Peano2lt!siB5mkrelI!#;$?!#[E34Znat5Nat2Z6inj_lt!#_j72eq01!sb>9is_nonneg!|&<>pow_po!sN'!#OQ7!#`y$!#]:<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xl$!#jb=!#IY$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#NtA1!sxA=!sx0C!xo<4find!#9';3fs!#9H,5Lists7ListDef3nth!x;=prod!#p+`!#>f/3ZRFK!t;A1!u<=snd!#l1@;bv_unsigne!#:Id6Apip4dp_S!sqi7d!#Vl$!sti5d!#:Pg!sr+za!#Gecp_zalloc!tcnf!tcb8zp_zfre!#ge_!#uT'9frame_im!#9q82or!#[rZ!u#+=zsl!#o9,!#Rt^4cell!#E[<eqb!#Dssset_status!#a&|1!uI<8eqb_spec!#4};7reflect00K!#5d96Forall02I!wAY!#a&$8sidecond!x~[!sn+c_deno!xwZ!#b`+3mkE!#6V<app!t/c6NoVa!#YzZ!sm,2F!#eCc3F0'K!x'i1K!$1E?5Instr;branch_!sX$2!tHY!#~~,4e!#@_%!tHR1!ujj5!u8j2!#EeE7!#C=H1!#6l75False!|o[!$'8-!#dcZ!#6f%<cell_read_!#Tf3!ty%8!#SC$_r!#UL<modul!#XE<9mod_small!#O$A9and_morph!sOB6eq_iff!t~9!#PT$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#QRDapp!ylF5!ylI3!#JuD7!#x>^3rdn!#inC1!$>/:?!s<26BvBase=bytes_le_to_Z!#:cB1!#9s_9scs!#9th=!t^%_of_rev!#Ut73and!t~[!t7,7pins_okI!#4rh!#T=@!#58F8!y{E!smG!zjF!sIF4!#6%dvv!wic8vb_go!#>ie8f!soj7rg!so$!#Cx_6!#cY$00K!slg!}oa7flat_ok!sk`6sok!sj\!wl-!v{&!wld;symex!#YI$!#O3g3dfC!ws`9sym!#KZ&!yRasentry00I!t]j!#K;`3run!wtd!uH$!t]%!$8u=N00!#Zo@5bv_eq!{taregs!{te_reg!#3qdchang!#EFZ!sn-sr_pi!$-?Z!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#@7^!v-+_log!#nz9x!$'`W!#\15HREGS_via!#HH79False_in!y9d:!$9&$_!#{vX!#f<0Slow6_2p;sx32_u64_nz!tnY!#?2,6szwrap!#P}i;!snj<!#]O|3!#x]iapart_ij!wHZFillWinMem5!sp$!#lJk:zr_!#@N$s!#W2i3!#HN?3!#G_E6!#MvJ>Riscv!sE+8store!#A6e>!#@E%!su&!#Wp2!#}-%e!#|DEe!#R~A7!#~=%!#Vb<to_nat!#Ew`!#@9%1!#RxU7CatExec6wbytes!#RXRZ_to_le_!sc%!#72f<DI_s!#i#&!v|69SatDivModCZ_mod!#~u%!$$4&!#[0:tra!#=0a6sr_get".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p FR64 := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p FR64).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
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
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold FR64; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition bc64_cond (X : deflate_state) : bool :=
  negb (ds_lookahead X =? 0) || (negb (flush =? 0) && negb (ds_status X =? 666)).
Definition bc64_pc (X : deflate_state) : word :=
  if bc64_cond X then ((waddr! (AddrP.f_deflate + 0xcd4)) : word) else if flush =? 0 then ((waddr! (AddrP.f_deflate + 0xe54)) : word) else ((waddr! (AddrP.f_deflate + 0xe4c)) : word).

Lemma blocks_cond_eq : forall X, blocks_cond X flush = negb (cs_avail_in (ds_strm X) =? 0) || bc64_cond X.
Proof. intros X. unfold blocks_cond, bc64_cond, Z_NO_FLUSH, FINISH_STATE. destruct (_ =? _), (_ =? _), (_ =? _), (_ =? _); reflexivity. Qed.

Lemma bc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcc4)) : word) m s6p_rom)
           (mkst R (if cs_avail_in (ds_strm X) =? 0 then ((waddr! (AddrP.f_deflate + 0xccc)) : word) else ((waddr! (AddrP.f_deflate + 0xcd4)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = getr regs 11
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hai. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_in) C8z.
  Local Ltac bc_fin R Hms HRG HR Hfr := exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [Ea|Ea].
  - rewrite Ea in C8z.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 8%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    bc_fin R Hms HRG HR Hfr.
  - pose proof (sx32_u64_nz (cs_avail_in (ds_strm X)) ltac:(lia)) as Hsx.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    bc_fin R Hms HRG HR Hfr.
Qed.

Lemma bc64_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  0 <= ds_lookahead X < 2 ^ 31 -> 0 <= ds_status X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xccc)) : word) m s6p_rom) (mkst R (bc64_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hlk Hst. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_lookahead C180. sc_cell Hsc ds6p_status C8.
  unfold bc64_pc, bc64_cond.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [El|El]; cbn [negb orb andb].
  - rewrite El in C180. destruct (Z.eqb_spec flush 0) as [Ef|Ef]; cbn [negb andb].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 12%nat
        [true; true] [RVal (ELit 0)] NoBounds (@nil Z).
      bc_fin R Hms HRG HR Hfr.
    + destruct (Z.eqb_spec (ds_status X) 666) as [Es|Es]; cbn [negb].
      * rewrite Es in C8.
        run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 14%nat
          [true; false; false] [RVal (ELit 0); RVal (ELit 666)] NoBounds (@nil Z).
        bc_fin R Hms HRG HR Hfr.
      * run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 14%nat
          [true; false; true] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 31)] [ds_status X].
        bc_fin R Hms HRG HR Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 12%nat
      [false] [RVal (EVar 36)] [(36%nat, 2 ^ 31)] [ds_lookahead X].
    bc_fin R Hms HRG HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma cfg6p_func_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + (addr! (AddrP.d_configuration_table + 0x68))) 8 AddrP.f_deflate_slow.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (addr! (AddrP.d_configuration_table + 0x68))))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma call_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> ds_level X = 6 -> ds_strategy X = 0 ->
  rom_clear m1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_slow) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd44)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hlv Hstr HR1. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. rewrite Hlv in C196. sc_cell Hsc ds6p_strategy C200. rewrite Hstr in C200.
  pose proof (cfg6p_func_cell m (img_DI _ _ _ _ _ _ _ _ _ HF m1 m X _ _ HDI HR1 ltac:(lia) ltac:(lia))) as CF.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat)] 16%nat
    [false; false; true] [RVal (ELit 6); RVal (ELit 0); RVal (ELit AddrP.f_deflate_slow)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma apart_from_shrink : forall a n a' n' l,
  apart_from (a, n) l -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_from (a', n') l.
Proof.
  intros a n a' n' l. induction l as [|[b k] l IH]; intros H H1 H2 H3; [exact I|].
  destruct H as [A B]. split; [| exact (IH B H1 H2 H3)]. unfold apart in *. cbn [fst snd] in *. lia.
Qed.

Lemma apart_all_shrink0 : forall a n a' n' l,
  apart_all ((a, n) :: l) -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_all ((a', n') :: l).
Proof. intros a n a' n' l [A B] H1 H2 H3. split; [exact (apart_from_shrink a n a' n' l A H1 H2 H3) | exact B]. Qed.

Lemma call_slow : forall regs m1 m X,
  DI m1 m X -> SSAFE X flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP -> getr regs 1 = ((waddr! (AddrP.f_deflate + 0xd44)) : word) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_slow) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m' s6p_rom)
    /\ DI m1 m' (fst (deflate_slow X flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_slow X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HSAFE P10 P11 P2 P1.
  pose proof HDI as (HB & HR & HS3). pose proof HS3 as (Ews & Ehs & Elbs).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. unfold DEFL_K6p in MF.
  (* [comment removed for export] *)
  assert (HL' : ZRH6p DSLOW_FRAME6 m S SP p zp X).
  { constructor.
    - unfold DSLOW_FRAME6. lia.
    - unfold zr_regions, DSLOW_FRAME6. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HRG0. unfold zr_regions, DEFL_K6p in HRG0.
      apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
    - rewrite Ein. exact (zrh_in _ _ _ _ _ _ _ HL).
    - exact (zrh_W _ _ _ _ _ _ _ HL).
    - exact (zrh_HD _ _ _ _ _ _ _ HL).
    - exact (zrh_PV _ _ _ _ _ _ _ HL).
    - unfold ZRF, DSLOW_FRAME6. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM0. unfold ZRF, DEFL_K6p in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
      constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
      eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
    - unfold zr_regions, DSLOW_FRAME6. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_apart _ _ _ _ _ _ _ HL) as HA0. unfold zr_regions, DEFL_K6p in HA0.
      apply (apart_all_shrink0 (sp - 416) 416); [exact HA0 | lia | lia | lia].
    - exact HRC.
    - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
      unfold ZRF, DSLOW_FRAME6, DEFL_K6p in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
    - exact (zrh_O _ _ _ _ _ _ _ HL). }
  assert (HZ : ZR6p m S p zp X).
  { unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays, ds6p_pendA. rewrite Epbl.
    repeat (split; [assumption|]). exact Zo. }
  destruct (SLOW m S p zp X flush ((waddr! (AddrP.f_deflate + 0xd44)) : word) SP regs HL' ltac:(apply ret_ok_even; reflexivity) HZ HRD HSAFE Hfl P10 P11 P2 P1)
    as (R & m' & Hms & HZ' & A10 & A2 & Hfr & Hag & Hrod & Hrom & Hgr & Hk).
  unfold A6P_DEFLATE_SLOW in Hms. symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|]. split; [| split; [exact A10 | split; [exact A2 | exact Hfr]]].
  set (X' := fst (deflate_slow X flush)) in *.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin. rewrite Eout in Kout.
  destruct HZ' as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
  (* [comment removed for export] *)
  assert (HFG : forall x, in_franges (ZRFo DSLOW_FRAME6 S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.GDo S p zp ds sp DEFL_K6p FR64 (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6p.GDo. unfold ZRFo, DSLOW_FRAME6, DEFL_K6p, FR64, ds6p_SIZE, zsl_SIZE in Hx |- *. rewrite Ews, Ehs, Elbs in Hx.
    cbn [in_franges] in Hx |- *. lia. }
  assert (HFF : forall x, in_franges (ZRFo DSLOW_FRAME6 S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.Fd S p zp ds sp DEFL_K6p) x).
  { intros x Hx. apply (GD_Fd _ _ _ _ _ _ _ _ _ _ _ HH). apply (GDo_GD _ _ _ _ _ _ _ (ds_strm X')); [exact (HFG x Hx) | lia]. }
  split; [| split; [| exact (conj Kws (conj Khs Klbs))]].
  - (* [comment removed for export] *)
    unfold BR. unfold ds6p_pendA in ZbA. rewrite Kbl in ZbA.
    split; [exact Zsc|]. split; [exact Zar|]. split; [exact Ztl|]. split; [exact ZbA|]. split; [exact Kbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | exact HFF]]|].
    split; [intros x Hx; apply Hgr; exact (MS x Hx)|]. split; [intros x Hx; apply Hgr; exact (MP x Hx)|].
    intros x Hx. apply Hgr. exact (HGR0 x Hx).
  - (* [comment removed for export] *)
    unfold DeflKit6p.RZ. unfold ds6p_windowA, ds6p_prevA, ds6p_headA in *.
    split; [exact ZwA|]. split; [exact ZpA|]. split; [exact ZhA|]. split; [exact Zzs|]. split; [exact Zzi|]. split; [exact Zzo|].
    split.
    + unfold DeflKit6p.RZmisc. split; [exact Hrod|]. split; [exact Hrom|].
      split; [eapply agree_out_trans; [eapply agree_out_weaken; [exact HAG | intros x Hx; eapply GDo_mono; [exact Hx | lia]]
                                    | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [unfold DEFL_K6p; intros x Hx; apply Hgr; apply MF; exact Hx|].
      intros x Hx. apply Hgr. exact (HGR x Hx).
    + unfold DeflKit6p.CST. rewrite Kin. repeat (split; [first [assumption | reflexivity | lia]|]). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition bst_st (X : deflate_state) (bs : block_state) : deflate_state :=
  match bs with finish_started | finish_done => set_status X 666 | _ => X end.
Definition bst_pc (X : deflate_state) (bs : block_state) : word :=
  match bs with
  | finish_done => ((waddr! (AddrP.f_deflate + 0xe4c)) : word)
  | _ => if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else ((waddr! (AddrP.f_deflate + 0xe54)) : word)
  end.

Lemma bst_blk : forall regs m1 m X bs,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code bs) -> bs <> block_done ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R (bst_pc X bs) M s6p_rom)
    /\ DI m1 M (bst_st X bs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P.Defl6_5p.FXG.Walk.HREGS R /\ (bs = finish_done -> getr R 11 = zw flush /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_5p ()) [] "#2e?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003nS1Bg005NS1Cg006iS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg0082S1Eg009AS1Ff3f2f1O<g00:KS1G!s],5flush!s[$f5O5g00;VS1H!tv%<0S1If6g00=1S1JQ!u}$=TS1K!uk$!v8$LO1S1Mg00>2S1Ng00>NS1OQ15Q1MO2dO3O2g00?1S1Pg00@5S1Qf2O1O1O3g00AFS1RQ1HQ1Cf!s6$_S1SO3O1g00C:S1Tg00CUS1Ug00D1S1Vg00DOS1Wg00ElS1Xf5!v]%Y!t5$GDS1ZQ1Yg00G`S1[Q!tx&!we&\!s6$1!s%-!s?&]!s,%^O1S1_O2S1`O2O2f4Q!w4HQ1EQ1Ff8f7f6O<Q!u'$H=S1ag00I>S1b!tU'!s%%1!s+1!s%2!sM/!tl&cO1S1d!vR$!s$+S1e!s71O1S1f!t77!s/%eO1S1g!sW3h!th:!sO4ig00JE!uv=O6S1j!vC1g00KNS1kg00KkS1l!sV$O1!t@$!|6$mO2S1nf8f7O;!vS%MJS1o!w7M9f8g00NSS1pf7!yI$OmS1q!s2&QES1rf7O1Q1Xf7O1O?Q1TQ1Hg00R]S1sg00S;S1t!sI%t!tm&O3!sL%Q!sG$TUS1u!sG%u!sG-HQ1sQ1l!s?%!uO'O3O2O2!zE$V2S1vQ1=!s%$vQ!~+$!uX%VLS1wQ1bg00WOS1xp,2fxf=Q1JQ1;!wS1!x/2!y4/!zf$y!wd,z!wu1O1S1{Q1NO3S1|f;g00XPS1}O5Q!t?'1g00Y[S1~f:f9O2f0Q1}O5!ur&!{YN<f0g00[0S20!sp%!{e$Q!#3g:1O5S21!w#'Cf9g00\ES22!w<,<Q1If2!v-$5!}d'4O1S23O1!uI%24O2Q1P!t$'!wX+!s`1M!sS&5!sS$g00]`S26p,1p!v>$27O3O2S28!#6o$Q16Q15O1S29!y8%^fS2:g00_FS2;!u[$`MS2<Q29Q25Q!s/&4!s/&!t{,dO1S2=!tI$!sB41Q!~#$2>!u?&g00`mS2?Q29!yS$3O3S2@O3S2A!y[$aMS2BO3S2C!uU,3f1O2S2DQ1If?f1O2O3!u7%i201rpB1120!zD%O2i211MpB0121O2i221R!s3$2!x]%aQ1bQ1fQ1hQ1iQ!}r3Q1n!x>$;!w]$!}IN<f;Q1pf:O1Q1q!s,%r!s,%Xf:!}:,!|N$t!s?%!}06Q1u!sB%!}'7:!}'7!tvS=f<Q1pf;!tv%!s,$r!s,%Xf;!tv4;!tv>;!tv;;!tv5Q!~t7Q!~o$!}Q+AQ1|f?Q!}e1Q1~f>f=!}`^@f0Q20!sk%!}[%!}?/=Q!}:$!{u+29Q!z5+!z+%C!z8%E!z/'!z&1!y}'!yx/!wTN?f>Q1pf=!wT%!s,$r!s,%Xf=!wT4>!wT>>!wT;>!wT7!s{-?!s{>?!s{;?!s{3!xOGEQ1|fC!xO6BfA!xO^D!xO%!sk$!xO5A!xODG!#3U-!xLE!vV'A!vV>B!vV;B!vV5!s]-C!s];C!s]1!w3GIQ1|fG!w36FfE!w3^H!w3%!sk$!w35E!w3DK!w3WufE!v8;F!v81g00am!#8/CHfGf=!#F-&c2S2F!sY/fH!sR'fGO8!sK%d=S2GQ1b!sB%fGO4!s>%eGS2HfGO1!s5%f^S2I!sM'p!sM,ggS2J!tY+fH!w>$g00hnS2K!sz%g00j2S2L!wY%2KfHg00k:S2M!#=Q$Q1nO3Q1<Q!#JT%@!sr&0O1g00lGS2NQ1?O1S2OO3O1S2P!sP+fJf1O1Q!s?%!#;|&31x!wE$!#9=%!s$'!tK$!v,1I!v,+H!v,$Q!v$%!s=$fH!uY$Q2HfH!u{$Q!uv%I!sV&!sC%!uq-I!uV+!sf$Q!ug-IQ!ub4!u;/K!u;4!u65!|#GNQ1|fL!|#6KfJ!|#^M!|#%!sk$!|#5J!|#DP!|#P!wi2K!wi+J!wi/L!wi$K!wi+K!wi/L!sV$K!wi5!wX,L!wi3L!wiAN!wiH!tl'M!tl$L!tl+L!tl/!t5$!sC+!tl-M!t[+M!tl3M!tlAO!tlD!yUGRQ1|fP!yU6OfN!yU^Q!yU%!sk$!yU5N!yUDT!yUQ!wG$O!wG$N!wG+O!wG/P!wG$O!wG5P!w6+P!wG3P!wGAR!wGF!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tWB!xvGVQ1|fT!xv6SfR!xv^U!xv%!sk$!xv5R!xvDX!xvQHfR!w2/T!w2$S!w25T!vy+T!w23T!w2AV!w2D!tK'U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xUGZQ1|fX!xU6WfV!xU^Y!xU%!sk$!xU5V!xUD\!xUQ!v~$W!v~$V!v~5X!vm+X!v~3X!v~AZ!v~B!t61Y!s}+Y!t63Y!t6A[!t6>!x4G^Q1|f\!x46[fZ!x4^]!x4%!sk$!x45Z!x4D`!x4Q!vi-[!vX+\!vi3\!viA^!vi@!sh$]!sy3]!syA_!sy<!wbGbQ1|f`!wb6_f^!wb^a!wb%!sk$!wb5^!wbDd!wbQKf_!vT3`!vTAb!vT>!sf$a!sfAc!sf:!w:GfQ1|fd!w:6cfb!w:^e!w:%!sk$!w:5b!w:Dh!w:Sc!vAAf!vA:fV!#ZCOffeQ1pfdO1Q1q!s,%r!s,%Xfd!#ZC%g00liS2QQ1bffg00mlS2R!ti'KQ1!#r7$o4S2Sg00oSS2TO1g0102S2UQ1sQ1pfeO1O2g011DS2V!s:/O7!vj$!t''12VS2W!t''\Q2S!s%$T!#f^$XQ!sw&q!sc%Q!sr&q!sr93\S2Y!sr-!se+r!se1r!se-g014bS2Z!sj$Q!#h'&!v[&1SQ1X!sS$6!sQ%5mS2[!sQ$!sH$!sD'!#Ry$176S2\!sA23!sA%8HS2]!wmMgff!sg'<g019US2^!sK$!vf&!uy&!uA&!sQ'5!yx'!#9BJkQ1|fi!|J6hfg!|J^j!|J%!sk$!|J5g!|JDm!|JQ!xn$hQ!zb3!y_'!xs'pfg!xs/!s5&!yZ/iQ!zI0!z<-h!z<1h!s`6!z7:!s`0r!s`0Z!s`&!z27h!z2&Q!z,%i!yj+h!z,&Q2\!s<2!#7R$!y{Njfi!sb'<Q!yv-h!yv%!s,$!u$$!sL'!yv2!us'j!vU<i!vU1i!vU3j!vU<!s`0r!s`0Z!s`&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}KQoQ1|fm!}K6lfk!}K^n!}K%!sk$!}K5k!}KDq!}KVl!y0<k!y01k!y03m!y0<l!y01l!y03m!y09l!y01m!xr+l!y0-!s<1!y0Tnfm!sb'!y00l!y0%!s,$!u$$!sL'5!|]7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!{yOsQ1|fq!{y6pfo!{y^r!{y%!sk$!{y5o!{yDu!{yVp!xL<o!xL1o!xL3q!xL9p!xL1q!x6+p!xL-!s<1!xLTrfq!sb'!xL0!u<$q!s,%r!s,%!sL%5!{=0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$r!s,%!sL%5!zYMwQ1|fu!zY6tfs!zY^v!zY%!sk$!zY5s!zYDy!zYQ!wh$t!wh9s!wh1u!wR+t!wh-!s<1!whTvfu!sb'!wh0t!wh%!s,$r!s,%!sL%5!yu-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$r!s,%!sL%5!yMK{Q1|fy!yM6xfw!yM^z!yM%!sk$!yM5w!yMD}!yMQ!w@$x!w&+w!w@-y!s<+x!w@Wzfy!sb'!w@0x!w@%!s,$r!s,%!sL%5!x}+\fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$r!s,%!sL%5!xbHp+01@Q1|f}!xe6|f{!xe^~!xe%!sk$!xe5{!xeCp+01B!xhQ\f|!w'+{!w'W~f}Q1Xf|!w'3|!w'%!s,$r!s,%!sL%5!xM&!t2M!w7$f~Q1Xf}!t53}!t5%!s,$r!s,%!sL%5!x8JDQ1|!vV$!x;5p+01A!tK$!xA]p+01C!xD$!st/!xJ4!yj%!xMFF!xMQ!w'QB!tr$Q1X!tu%1!$,e%1:_S2_!sG$O1Q1T!sz&!s6+Q2Jg01;nS2`!t1@!t#&AO1O8!v6$!si%!z1%K!s3$g01=8S2a!s\'O2S2bQ1EO!#_-2p+01D!#lX@!y<,!ty+q!s0+r!s0+X!s0&!yHLH!yH&F!yH9E!ti$!yHaG!yH+!st'!yH8D!yHGJ!yHM!sJ%f0Q!x\%D!x\2E!x\'Q!xWID!xW'!uJ$E!xW/EQ!xE=G!#qwB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#n^>!y}1F!y}+F!y}+F!y}+F!y}NL!y}&J!y}9!xJ$H!y}aK!y}+!st'!y}8H!y}GN!y}U!x6,H!x6RH!x6'J!u3$!x6/I!x6>K!#snB!tNKI!tN'!tA$J!tN/J!tN>L!#pm<!y\1J!y\+J!y\+J!y\+J!y\NP!y\&N!y\9!wD$L!y\aO!y\+!st'!y\8L!y\GR!#4[V!w|KK!w|'!tv&!w|-M!w|>O!#ukA!v}%!sf=P!#uk:!xb1N!xb+N!xb+N!xb+N!xbNT!xb&R!xb9Q!tc$!xbaS!xb+!st'!xb8P!xbGV!xbWK!t,&!w<<S!w<IQ!w<+Q!w<+Q!w<+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!wp%!u|%s!#ns'!tb$O1O2Q1kQ1\!$M},2S2c!wK&!sX/q!sX-!$NQ6!#\^&!sM-u!sM2g01=US2dg01>cS2e!tp&SO!v9$!s5$!sW&1S2f!t'-g01@<S2gg01@YS2hg01A9S2i!sA%AYS2j!sr/O2O1S2kQ1W!s</S2lO2Q2gQ2hQ!sa$Q!s\%!tA'O2S2mO1S2n!s_&!s?/o!t\&UQ1VQ!so$1UQ2nQ2k!y2'O2!#NlKY!{w&W!{w9Vp+01U!{waX!{w+!st'!{w8U!{wG[!#IZO!y}5U!#b_$!yk<V!ykIV!yk9Q2dQ!ya+V!ya%!yR/!x`6!sO'!y>%p!y>,!s<$S2qO2Q!x`2q!x`,p!x`1!uH7W!uHIW!uHFW!uHKW!uH,r!uH,!s<$S2s!uH5s!uH,r!{$T]!{$&[!{$9Zp+01Y!{$a\!{$+!st'!{$8Y!{$G_!{$]!x>$Y!x>IZ!x>FZ!x>KZ!x>,t!x>,!s<$S2u!x>5u!x>,t!z^>!tw$[!twF[!twK[!tw,v!tw,!s<$S2w!tw5w!tw,v!z5Ra!z5&_!z59^p+01]!z5a`!z5+!st'!z58]!z5Gc!z5]!wm$]!wmF^!wmK^!wm,x!wm,!s<$S2y!wm5y!wm,x!yd2!tN/_!tNK_!tN,z!tN,!s<$S2{!tN5{!tN,z!y;Pe!y;&c!y;9bp+01a!y;ad!y;+!st'!y;8a!y;Gg!y;S!wD/a!wDKb!wD,|!wD,!s<$S2}!wD5}!wD,|!#3P3!t/7c!t/,~!t/,!s<$S30!t/4!s9$!t/&~!xKNi!xK&g!xK9fp+01e!xKah!xK+!st'!xK8e!xKGk!~`W!v}7e!v}'!vz,!s9&!vw2!sE+f!sE&!w'&!sx4!sF&!s&$2!sf6g!sfBg!sf,!x&Jm!x&&k!x&9jp+01i!x&al!x&+!st'!x&8i!x&Go!x&Q!v\1i!v\Bj!v\,g01C4S31!#8L,p!vE$!sg%s!$'g$!v_%!$?2:f0!$>}'!u}$!t&$7i241z!tr$4frQ2cfEO6!st,l!$@$=c!su0!$5\&!tr0q!t7+!tr0n!$6Y1!th,!sW$!$2z%!tc&o!#B2+fB!tj/m!$7G2!sN+!st0l!tg7r!t6+!tg0o!$/G1!tg,!sW$n!tg0l!#<d+f?!tg/!$5[3!sN+!st0!u]&g01CP!{#C!%42'ra!{4/,2HH!z{%!}R&E!sD$!yj$!sN&[Q!%>s+^O1S32O1S33O2S34O2S35O2S36!si-Vp,1SO2S37!zW$gp,1S!%7~9!s+'23!zh$!s$2S38O2Q!t4%9O2S3:!t4'ZQ1V!yo+!{g&g!z$,2c!s^&O2S3;!ti/!x`+!s[,W!s[7<!s[1Y!s[3!we+!#W}$!#As'2!sj-=!sj1M!sj3!$RO,!s[,>!s[1!%7U&2S3?!s^'6!|^-!vq/]!vX/@O2S3A!v[&BO2S3C!t$/g01DcS3D!y9$!tc-!s8+Q2oO2S3E!tg+F!sb/EiS3G!sb+S3HQ1Z!se$!s;'!|5&2f!v00IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3P!#8u$36Q3P!#8@H25!#8@$23!#8@722p+021!#8@_24!#8@&!st+!#8@621!#8@E27!#8@O!v#&TQ3:Q3O!v0J9!v0&7!v096!vT$!v0a8!v0+!st'!v085!v0G;!v0Q!v#%TQ3;Q3N!v0J=!v0&;!v09:!vT$!v0a<!v0+!st'!v089!v0G?!v0Q!v#%TQ3<Q3M!v0JA!v0&?!v09>!vT$!v0a@!v0+!st'!v08=!v0GC!v0Q!v#%TQ3=Q3L!v0JE!v0&C!v09B!vT$!v0aD!v0+!st'!v08A!v0G!%:LP!v#&TQ3>Q3K!v0JI!v0&G!v09!uI$E!v0aH!v0+!st'!v08E!v0G!%9IP!v#&TQ3CQ3J!v0JM!v0&K!v09J!vT$!v0aL!v0+!st'!v08I!v0GO!v0Q!v#%TQ3FQ3I!v0JQ!v0&O!v09N!vT$!v0aP!v0+!st'!v08M!v0GS!v0QFQ3Ig01Fn!#H-d!#G@$!%T`%2S3QQ1U!s6'Q1K!%U:$3RO2S3SO2p+02B!$oCNp+02R!wW&p!vT$!#wW&!s0%r!s0+X!s0&!%Jr$!#K;&2R!$gjD!t,$O1!$TW+!s8,!$]U,!ss&!$^:8!si4q!si>!$V&8!si4r!si3Z!si,!$O:5!sT'!$O=+!sR$!sI$!sE-!$IB%!sB8!{+$!$>fP2S!t`%!sk,<!#|P02!#}+'2!#}+'2!#}+'!sX$!$oIRp+02W!}V&U!}V9T!ti$!}VaV!}V+!st'!}V8S!}VGY!}VP!yC+T!z{IS!z{4S!z86U!z{?T!z{4T!si9!z{=T!z{4T!z{6U!z{<T!z{4U!z_/T!z{1!sB4!z{WV!t`%!sk,!z{3T!z{+T!z{+T!z{+TO!$pN:!t'$!w6?U!w64U!w66V!w6?U!w64U!w66V!w6<U!w64V!vr/U!w61!sB4!w6WW!t`%!sk,!w63U!w6+U!w6+U!w6+UO!$q/Rp+02[!#31%Y!#318!t$$W!#31`Z!#31'!st'!#317W!#31F]!#31XX!z+?W!z+4W!z+6Y!z+?X!z+4X!z+6Y!z+<X!z+4Y!yh/X!z+1!sB4!z+WZ!t`%!sk,!z+3X!z++X!z++X!z++XO!$r'8!t%$!vI?Y!vI4Y!vI6Z!vI<Y!vI4Z!v,/Y!vI1!sB4!vIW[!t`%!sk,!vI3Y!vI+Y!vI+Y!vI+YO!$r[Pp+02_!}M&]!}M9!uR$[!}Ma^!}M+!st'!}M8[!}MGa!}MY\!y??[!y?4[!y?6]!y?<\!y?4]!x{/\!y?1!sB4!y?W^!t`%!sk,!y?3\!y?+\!y?+\!y?+\O!$sN6!t#$!u\<]!u\4^!u@/]!u\1!sB4!u\W_!t`%!sk,!u\3]!u\+]!u\+]!u\+]O!$suNp+02c!{s&a!{s9`!tc$!{sab!{s+!st'!{s8_!{sGe!{sQ!xR'`!xR<_!xR4a!x6/`!xR1!sB4!xRW!t4%!sk-!xR3`!xR+`!xR+`!xR+`O!$t_4!s}%!tj-a!u-1!sB4!u-Wc!sp$!sk-!u-3a!u-+a!u-+a!u-+aO!$u$Lp+02g!zX&e!zX9d!ta$!zXaf!zX+!st'!zX8c!zXGi!zXQ!w|'d!w`/c!w|1e!sB/d!w|Zf!vb&!sk+!w|3d!w|+d!w|+d!w|+dO!$ud/!sx%!te-e!teZg!sp$!sk-!te3e!te+e!te+e!te+!%E7%!yaJk!ya&i!ya9h!t_$!yaaj!ya+!st'!ya8g!yaG!%EHQ!w[$h!w[/g!w[Zj!vC&!sk$h!w[6h!w[+h!w[+h!w[+!%Bt%!tGVk!tL$!sm&i!tG6i!tG+i!tG+i!tG+i!$]-L2o!xz&m!xz9l!t]$!xzan!xz+!st'!xz8k!xzF31!xzQ!w=Qm!tr$!vc&k!$vi%!$q-$2mO1!$oL-!s6&!$cnK2l!$cn%2n!sd%!zN%K!wA%!$^p;2o!$vMM!tb%q!s0+r!s0+X!s0&!y+K33!y+%31!y+83!x;$o!y+`32!y+'!st+!y+8o!y+G5!y+M!sJ%f!$vM%2o!xE130!xERo!xE&31!sd%!xE,30!xE=32!$vMK31!t`Q30!t`'2!sd%!t`-1!t`>3!$vMK!t`%q!s0+r!s0+X!s0&!y}L7!y}&5!y}94!tg$!y}a6!y}+!st'!y}733!y}G9!y}U!x6,3!x6R3!x6'5!u3$!x6/4!x6>6!$vMi34!tN'6!tS$!tN/5!tN>7!$vMI35!y\+5!y\+5!y\+5!y\N;!y\&9!y\9!u;$7!y\a:!y\+!st'!y\87!y\G=!#4[V!w|K6!w|'!tv&!w|-8!w|>:!$vMD39!sf>;!$r7G39!xb+9!xb+9!xb+9!xbN?!xb&=!xb9<!tc$!xba>!xb+!st'!xb8;!xbGA!xbWK!t,&!w<<>!w<I<!w<+<!w<+<!w<+<O1O5g01H>S3T!v?C!$#m=!%m4&!s%%XO1S3UO1S3VO1S3WO1S3Xg01IMS3Yg01J8S3ZQ3X!sV&3!sV$[O1S3\O2Q1ZQ1K!&T;$3]!s1$8O1S3^O2S3_g01JPS3`g01K5S3aQ1sQ3ZQ2hQ1Zg01KTS3bQ3XQ3]g01L6S3c!sH$]O2S3dQ3\Q3^Q!s:&!sw$eO<g01LPS3f!$QW13=!$QW$S3gO1!$Fq&hQ3!%hy$3fQ2mO1S3h!sA'nO2S3ig01M5S3jQ1\Q!$KN$k!$J0%1\O2S3l!sU&33!u`&VQ34!xf'S3m!s/'n!sN&!s\%og01M]S3pg01N9S3q!t,%f1O3pB0000i252Ha!y\$5S3rQ3oQ3p!t9'!t-+!y7$5S3sQ!to%1_O2S3tQ!td+1_!td+1`!td,u!s/'v!t#&!tO%1_!tO,!tI'w!tI0!sk,!tI'xf1Q3cg01N]g01OC!uZ'O2Q3leS3yO1S3zQ3uf4Q!s3%{Q3mQ2?g01OdS3|O1g01PPS3}Q!s3&Q0S3~Q1s!s3%NS40!s3+lS41g01RPS42!s;'S;S43g01SZS44Q44g01T:S45g01TZS46!$|@$UES47!yQ+48g01UhS49Q!s<&^O2S4:O4g01VOS4;O7g01VoQ!t6&Q45O2S4<g01WQf0f2Q3cQ2:g01XCS4=O2S4>Q1H!s9&cf0f2O2Q4=O3dg01YOQ1sQ1Vf1O3O4S4?i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3_f0i297__arith!s<$9i2:7__sat14!s7$:i2;!s7&2!s7$;i2<!s7&1!s7$<!s='=!s=&3!s7$=!se'>5cstr0!s5$>i2?4cstr!s4$?O4O>Q2K!#3S$g01YnS4@!uL$sg01ZKS4Ag01ZgS4B!s<%O2S4CQ3Xg01[GQ1!&iB%2sp!#440O6S4Dg01\TS4E!s`%!yY$VO4S4FO4S4GO3g01]4S4H!sF&4GO3!#6A$1TQ1!$%1+g01]QS4IQ1;f0O2S4J!{d%4JQ3AO2O2S4Kf4f1f2f1!sG%LO2i2@2Hx!{U$@!s+$!t#$4K!#7B/A!#7B0!sQ$1123Q!#6c`3[Q3YQ3Z!s/$!#6%,]O1S4M!zS&NQ3`Q!#5o0Q3bQ3[Q4M!#5Q%4MO2!#5b&eO<Q!#5R4?!#5R%4O!#5R-4O!#5R$hQ3iQ3kQ3nQ3rQ3sQ3tQ3vQ3wQ3xQ!}t$Q!}m'!}[$Q!}c&Q!}^&Q!}Y&Q41!|?,3Q!}E$Q45Q!};$!|x&!tz$49Q4:O4Q4;O7Q4<Q4?!{p%!{d%!{[&4Nf!zI%9!z^%!z{%!{//!z|/!zs%!zk6Q!zf'Q4AQ4C!vW$DQ!yr%PO3Q!ym,P!ym1!$WE+!y_/E!y_%Qf6f1Q4L!#>%%!yQ/Q!yQ0C!yQ:g01^;!yG3HPO4!#7V$p,1SO2g01_F!sK=!$ZQ,g01`T!sP83Hg01a`!sl9!$]u%g01blS4!$9q$!y&$1ZQ!s5+!$_},:O1S4SO2S4TO2!tD$d5!t$CeAS4U!t$1!s5'Q!sm+fI!|WSp,2HFO:g01gXS4V!$]G&!|t'!$]F12Q2>!$`}/4WO2S4XQ4WO2!sT6!s%3:O1!s$5S4!%%}%U!sh1!&yb1!sq21Q!&yS2!s$3Q4XO2O2p+03D!&r;:p+03JO!%:e'<!#Er%K!&oh%3^!&qG$4ZO!&qt$1S!%'l-!sU31\!sU&[!sU$!ve+!xZ%\O1S4]!sd>!$f/$7O1S4^O1S4_!st&`O2Q27O3!s\<2!$ed%S4a!sY&bO!&st2O!#peK3N!#Jg%L!#Jg8K!vS%!#Jg_M!#Jg'!st'!#Jg7J!#JgF!&YtP!vb/MQ!xGBNQ!x9$!w|7NQ!w^9NQ!wC<!sg1O!t&=O!t&:O!t&9!xEJR!xE&P!xE9O!u4$!xEaQ!xE+!st'!xE8N!xEGT!xE\Q!vx=R!vx:R!vx;!se1S!se:S!se7!w]JV!w]&T!w]9S!tm$!w]aU!w]+!st'!w]8R!w]GX!w]\U!v[:V!v[7g01h2!#{G$3!$G};3TO1p+02PO7g01i?S4c!sY,!$q,19O1S4dO2S4eQ3!$}#+3TO1!#YZ$C!tc0YQ!'&c%Q1Qf0!sJ$3!#?x&Cf1Q!'7V$!xQJ!%@d%3!%@d4CQ1<f4Q2:Q1<g01jAS4f!tj,!%='$4gQ1VO2!'0<3!'061!'/u44h!#8\%i!'0x9!$w{1!s/%y!sh/j!sy3k!sy&ln010!s#$20000S4mQ!s%%!t86!#=V&!st5n!st&oi2A2bsn0112A000401!s$$0!{\_\f0!w#$Bf4!vk$!s'$g01j^S4p!s3$!tu'!#?P-2Q1L!tu3qO2S4rQ4r!to-!s#&!|W4f4!|TG!%DgMi2B3Hbd!sK$Bi2C3P1!sX%!}j$!#4N0X!zt$S4s!zw%g01l9S4t!u>$!z},Q4t!z~&g01mTS4u!z1,!%IN$4v!z1$g01n6S4w!s]$sQ!s<%3Q4f!s1&2O2Q!zn/X!sc%x!sB$S4yQ2:Q!sd+!sL+Y!sL%z!ss%!|PI`!|P&^!|P3!|H$f3Q4iQ!zR3!yR&S4{!yUX_f0!}r$!xP4Q4t!xQ$S4|!xT+S4}!xW9b!#6,M1!w-'!~O$3S4~!%-?%!vY+!%F{$50!sL$!#5B&]Q4eQ3Vf0O5!sq$4f6Q1Vf0O6!sJ,\!sJ%Q1VO5g01nYS51g01o:S52g020BS53!su'g021HS5!|C$_g022LS55Q1sQ2<Q1sp,1S!s0%Q4\!s9'!$dA%!s=%!#6u'2?Q1sO!'84%O3S56g022iS57O3S58g0240S59g0253S5:O4S5;O3S5<g0267S5=Q4=g027?S5>g0281S5?Q1VO1Q5?Q1\O1S5@O4S5AQ2<Q52Q!sW'99S5BQ!sR/VO1O4S5C!sO%g029kS5Dg02;3S5E!#e}0!s%g3!tk$FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5!tA$]O1S5^O1S5_O1S5`O1S5aQ4dQ3V!v#/b!vP,2BQ5>!vK7cQ2?Q52O1O3S5dO3S5eO3S5f!#Xf5\O1O1O2S5gO1S5!#fz'hQ5g!s>%i!#Xl6jQ1\!#M1$5j!#eC+4SO!#eC&4T!#eC'5k!s/'l!#eC/4S!#eC35m!#eC/4TO2S5n!#eF/5o!#Z:85kf7!#e6$5p!#ZGEg02<;S5q!#ZL8!#ZcD1VO2S5rg02<_S5!s<+\O2S5t!#Zv%O6!#Zx;!#6U%VQ1\O3g02=FS5!#hb%!#[9&i2D!#c&$!sa&Di2E!s7&!#ct$Ei2F!s7&!#ct$Fi2G!s7&!#ct$G!s='H!s=&!#ct$H!se'I!s=&5!s7$I!t5%!#\5-S5v!#9p&sg02=cS5wQ5;!z%+2S5xQ!s9&@O2O3O1eQ!#4<+!s>$AO4eQ51!zq$<Q5CQ5e!#`C%!vb%y!v'&5xQ5xO3eS5z!si3C!si1bQ5dg02>gS5{!#6F0!#dg$f0g02@1S5|!w''s!w7+f0!z1$124S5}Q5hQ!{F85jQ5lQ5mQ!z+=Q!y}H!yaA5rQ5sQ5r!#a>B!yD,VO3!#aI/!wt%E!xV%!xb/!xW/!xL5S5~!xO%g02@OS60!t'$!#]z$kQ3^Q2hQ3VO1S61O2S62O2S63O2S64g02@oS65Q1VQ63Q3YQ1!%JD'VO2S66!~_&!sV%7O2S68Q1TQ!s?+!t5/1mO2S69O2S6:O2S6;O2S6<g02ARS6=Q66Q67!s+$;g02B;S6>!s4$6Q3cp-0Q66O2O3Q3`Q!#jU%ZQ1sf0!#bh&Z!s=%g02BaS6?Q1Z!#il$O1i2J1y!sM$J!sS%S6@!u9%Q5yQ63Q6:g02C?S6A!t%'!s%/[!t50!s19[!sS&!{Q$g02CeS6B!t_+DHS6CQ1[!t_&4O2i2K1m!sc$Ki2L1n!s1$L!vI$\!|>'\O2S6DQ62Q69Q!ti9k!tiFk!ti/Q!td'Q6CQ1k!t_,!tZ%!tU&3^!#jy$Q61Q1mg02Dl!#kX%!s%%2hQ2h!t>:3a!t8&2hf0O!#Ak&3!}e$m!uQ'!xw$EO<S6FOBOBS6GO<O6S6H!}Z<!#9z$!yS%I!#9z+69O2Q6;!#9i%6J!s/'K!#9r/69!#9r36L!#9r/6:!#x716M!~uK6Jf:!#:%$6N!#:%HEQS6O!#:%T5rg02F5S6P!#3K-!#3xA49g02F\S6Q!s7$tQ10Q19O1O3S6R!#:X&!#4:=!~%44dO2S6SO2S6TO2!#:]+M!#9T%8!s7$M!#4^Xi2N!sm&!tO%N!ss->S6U!s/$?O4O3O6O8Q1vQ3}!'B-$6VQ6V!#Io&>Q6VO1S6Wg02G?S6X!#9-%^Q1PQ2gQ5wQ!#G[$`Q58Q59Q5:O4S6YQ5aO2S6Z!u[&[O1Q3VO4g02H?S6\Q6Vf0O2S6]!#Xf%sg02HaS6^f0O1Q5wQ6Y!#;s,6_O3!{e&AO2!#;p3b!#;,0!#CK'Q!#;X4cO4eg02I^S6`!sV%O2O6!s$%g02J?S6a!sW/!#Da%AQ5fO3O4S6beQ6bg02KFS6c!sB$!t/'^Q6YO3S6d!s['c!s/'!#EP'C!sv,!#E>'O3S6e!s,%ff0O4Q!tO+^Q6YQ6fO4S6geQ6gg02LTS6h!#R\/aQ4ZO2S6i!#fP=aQ4[O2S6jQ4]O3S6k!sG6`O2S6lQ27O3S6m!sG6bO2S6n!#]H1S6o!sQ525O2S6pQ1P!x-%3S6qQ3pO2S6rO2S6sO2S6tO2fCQ6hQ6kQ6tf?!s1$mQ6sf;!s1$oQ6rf:!s1$qQ3pf8Q1NO4!s$'S6u!tF,!ur$!zH,a!zH0vQ5EQ5]O1S6wO2!v<16j!s_&!sL&^O1S6x!sL4l!sL-!{<$y!sG2n!sm1_O1S6z!sm4p!sL-!{@,!&Mn$3!%{N,S6|eQ6|eg02LoS6}Q6v!vv&<Q4B!|9%N7S6~O2S70Q!$%2$6~Q3^Q6wO4S71Q2<Q!s@/1\Q6xO4S72!s@34_Q5aO4S73!s@4aQ6zO4S74!st4M!#MH+Q2?Q70O1S75!#RP&O3S76O3S77eQ77Q6hQ1TQ37Q1Zp!%Xo6!s%~!s%H4Y!#^70!s$5S78!sIC!s$AS79O1S7:O2S7;O2S7!#~e$!#D,&4\O2S7=Q1ZQ4\Q!sM%>O2S7!'^J$TQ3Q!v[$!#Vn%3]O2S7@O2S7A!sG'?Q1!$yt+!si&BO2S7C!}-%7DO2S7EO2S7FQ6hQ37Q7;!#R25!%s]%S7GO1S7H!#R2+7G!s>%I!#Ij^p-0!t<$!#=l0g02O?S7JQ1sf!t2$K!#=v,O]S7L!#=,7!#>5XQ6Pg02PAS7MQ1sQ13O2S7N!#=S%S7Og02Pd!sh7f3O6S7PO7S7QQ2NQ44O1Q7OO8!#>-:i2O4__x1pB012Oi2P4__p!s4%PS7R!v&&!xs'f0O2S7S!uw%!s:'!s3$U!#B&,O!s+$PS7Vf0Q39p,1Sp+01fO!#QU$!#LH_!#>N$Q7HQ!xSwQ!xD,Q!x?Q7P!xB@g02QHS7WQ1sQ7N!$<A&8O2S7XO3S7YQ6PQ!#C8-3!#Z{$7Z!xc+[O7S7\!xC+!yX@7NQ!$=O'!|u%]!sn+^!x{=!xs%!xk'_!xk+f1!$,R$f0Q!%g&+7`O2S7aQ1Zf!~&'b!xs7cf0Q37!xsvO4S7dQ6hQ7?Q7E!s/$=Q7>!y2~!y2Z!$8BFWO2Q6PQ!~C+Q7PO7!x[I!#35&Qk!yt04SO2O3S7e!#Ij&!xeJf!~R04Wf0O2f!$1z&VQ2af1!#aP$7g!#MX/!x_+hf0Q35!$19&1j!~U~!~U~!~UhQ7N!xD$Z!#N6+!}vIeQ49Q!}k+!x%Ki!}h1f0!%lY%Q1ZQ7g!}[$!ww7jf0!xY%!wz$O2S7k!x+wO4S7l!}]$AQ7DQ6hQ3QQ7@!xCeQ7RQ!#9b$S!$8O'!&R{$!u1k!z7~!z7~P!#9^&RO2!z?S!#97$8!z?Rm!z?5R!z?&f1Q3]!z>9nf0Q3Q!x%zO4S7o!z4$CQ3p!z4$?Q7B!z4oB!$/&++01R!z5~!z5~!z5j!#@p1@!#9z$p!#5\1S7q!#Et+!#?wKr!#?w7@O2S7s!%zs&7tQ!#?m8uf0Q3?!wp{O4S7v!#UQ,!#MP-g02RNS7!#UN&b!#UN-7xQ5]O2S7y!#7L%yQ7:O!$?8&!#N9&7wQ7xQ5^O2S7z!sO&z!sO>_O2S7{!sO&{!}-$!sO9`O2S7|!sO&|!sx'!#U<+S7}eQ7}eg02SRS7~Q7x!#U5%3aQ1sO2S80Q4E!#gQ%5]Q7:O4S81Q2<Q!s@0^!s@&2!s@4_Q3]O4S83!s@4`!sZ&4Q2?Q80O1S8!#Tl'S86O2S87eQ87Q1NQ3peQ3peS88g02T[S89!w4&c!w4/8:Q85O2S8;eQ8;Q6hg02UdS8<!#]`%b!s[&d!s[0=Q4Eg02VlS8>Q2:g02X2S8?Q!#}S$!#V#'4!&GS$1S8@O3S8AQ2BO4S8!s'$!#4%&!#SP%eO2S8DQ!&+o18@O2!#{Y$8E!#RS5a!#RS%8FO1S8G!#RS+8F!s>%H!#3/~!#3/;!#Pv,!#E|D!~~34d!~~$8I!#9^P8J!t}&!#Q:&Q2gf1!#fB$8K!#9[78L!#7P4T!#7Pm8GQ!wG~!wG@q!#=iI!wA18!#7A$8M!#Q00;O3S8N!wURO!wU't!#7=%!{3%S8P!$+V,!wU1Q!#754T!#75o8R!#5D+!#lo$8=!#dF$8S!z6%!&5{&8S!}1,O2eg02Y8S8TQ8=Q8AO2eQ2:p-0Q4HQ!~^$Q8BO3S8Ug02Z=S8V!#3B'8=Q4@!sJ0WO4Q!so&WO2!$:`,101eQ8CeQ1NO4g02[AS8X!so/!#6c$!sr$O2S8YQ8BQ2?Q8YO1S8ZO3S8[O4S8\eQ8\g02\JS8]p,2fxQ1bg02]VS8^Q5KQ2<Q2:Q4=!s/32!su$2:!#lH%8_O3S8`Q2<Q1>Q6~O1Q6\Q6~!#g$+Q2?!sA'O1S8aO3S8bQ76Q86Q8[p+03eQ56Q57!#66$Q1{!$=l%cQ1}g02^_S8cQ5?Q4hO1S8dQ2<!t-$E!%m+%!s4+!'d_'8e!s<&6x!sE,3UO1S8f!s7-VO1S8g!s7-WO1S8h!s7-XO1S8i!s7-[O1S8j!t+'w!s@'a!s/'!$6-%!s4TEQ5K!s40L!s40M!s40N!s40O!s40P!s40Q!s40R!s4+6z!s=-!vc05U!s40!tq1W!s40X!s40Y!s40Z!s40[!s40\O1Q2?!x~%3!s$ES8kO3S8l!s2%m!sK9Q2?g02_hS8nO1Q2SQ5`O1S8oQ!#>X$!#?='!#?+'!#>s'84Q!#>|12T!#=0%79!yd%pO!sJ5!%tA%!sB8X!s=83U!s=9V!s=9W!s=9!t&:[!s=9\!s=85F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9!xQ95!xQ95!xQ95!xQ95Y!s=9Z!s=9!y#95!y#&!#G4+!s$[S8q!s1,r!t6$>Q8AQ2?Q8>O1O3S8sQ2?!#:%%8>O2S8tO1S8u!sI'Q!#:G$!s%%6~!#J2%vQ3aO2S8wQ6~O2S8xQ4EQ!s4$!s/$vQ3aQ4E!sV%!#Gm$O4Q3VO4S8y!#w[08xO1S8zO3S8{O9S8|Q6fQ3cQ4Bg02`nS8}Q3}!$$0$2S8!t,%!s9+Q!sU$O4S90O2Q1HQ8~g02b7S91Q1bQ!#;h$4=Q8`Q8bg02c8S92Q1{!#:u%!#HN$56O2S93Q8[O5Q!$%D&8Q90O3dQ4>g02dDS94Q16f0O1Q1!%?7$!#|=%6f2O1f1f0!$+m&Q4If3!%%0$!+^:%O3S95!#AX$!sI,!#eG$!s/$0O2!sc&6f3O1!sA$!$Q%%S96Q95!sB&4O1!t$$!sB&g02db!$}]%3f0n20!#?d&12!$X,%i2Q2b!$-+$Qi2R2b!#rU$!+_;$LS97Q!uM496pB112Q!s+$R!s+$LS98f0Q1;Q1|Q1PQ1{O1S99!$7^&{!w@%!uM$!sK%!uO$Q1;Q99O2O3dO4i2S1!#CW$SS9:f4!+r:$f0O!&Cq-Tg02eFS9;!#Nb%f!#Nb-9<g02fKS9=Q8|O1S9>f!%Jz&9Q1HQ2:Q!+c{$2gOS9?g02hWS9@Q76g02i_S9AO2S9BQ9>O2O2Q2BO3S9!$ak+!wV%S9!$UO&h!s5%EO3S9F!#F\,0!tu%jbS9G!#CT%dQ9<Q8|O4!$XF4f!#AX%!+'v$S9H!$XI'0!$&a%!uM$kfS9I!uM&JO2O1g02lhS9KQ9<!se$g02moS9L!sJ&MO!&S@$!+b#&!x=$!$s#0TQ!ve+g!ve0NQ!vX0!uy+!up+!%c,%S9O!um2Q!uh+eQ9N!uh:!%ej%3!%ej$S9P!uh5NQ!u[%Q9KQ9N!sv&!uI9!$\MI!&ll%3!&ll$S9Q!$\P,4i!$\7&9R!$\7Wh!$\7$f!$\7-!$[u:k!yL%S!$[x0S9T!#Yb%9UO!$k,7!ww1i!ww0V!ww=9SO3S9W!wn<gQ9V!wn/!v7-!wT+V!wT/V!s\&!wT3!tm0j!tm0XQ9>f1!tm5!v2+l!v2%YO3S9Z!ty<hQ9X!yi:j!xL&h!x5&[!$kH-!u;%X!u;/X!sv&!u;1!yaJ!&nK%3!&nK$S9\Q!yMZl!yM%j!yMGo!vA%]!yM3^!yM'_!yM8!wX+l!wX-Q9>f3!wU51If6!t4%`Q9]O3S9a!wR<k!s}&m!xW0b!y`0\!wK+4!wK'b!wK/!so&!wK4!td47!td%c!v%%40!s5%dO3S9e!tp<l!tp&n!tp0f!yW:n!xB&l!xB&g!u2+5!u2'f!u2/f!sS%!u20!yUI41!t9&o!t9&h!yUZ40!yU%n!yUF4!+v_$9i!yU3j!yU'k!yU8!wO29!sl%l!s{&2!#8U&m!wL<o!wL%41!wL0n!y>0h!w2+8!w2'n!w2/n!so%!w22!t3,40!t3&2!t30o!xY942!wF%4!#8A&p!tM+9!tM'o!tM/o!sS%!tM-!xWJ!&i9%4!s]%S9q!xW[4!xW$42!xWG!&hW;S9r!#3$8!vd'2!vd&4!#30-!wn/q!vG+<!$EY-45!w=0s!vZ/s!uv%!vZ0!vE36!vE&4!vE&t!t5+=Q1P!#[p$9u!sH,O3S9v!$V@+!tj%!s[2!tj+6!tj0wQ8d!tj+w!sy%2?Q8n!$F;$!to:!%eF%4!%eF$S9x!t:+>Q!tg%!s@%!w<'ef0O1Q9vQ97Q!#G<&4iQ9u!%Dt&h!#G414i!#G4+u!#G4%!#G/&y!}4'J!sP$hQ1NQ1O!s2%O2dO3Q9uO3S9zQ5|Q1<Q9u!sT$!u:3!&mS%4!&mS$S9{!u:+@!ys%!s?%O3i2T1b!vz$TS9|!#AS%O6!sx58!sx&6!sx&}!sx+?Q4i!s@,O3!x%&!{ZQ8!tc$!sm$O<S9~g02o2S:0!}/G<!ti&:!ti%:1!}/[;!v:%9!}/G>f1O2S:!}29:3!}23fAQ:0!u:>!%eu%4!%eu$S:4!v}+B!#F-+!uKX:!uK%8!uK%!,4A:BO5S:5!ug$|Q1!$RS+fCQ24O2S:6!$R{2:7!sK05O2S:8!$Si$:9O2S::!#R>%!v]/1IfD!vW%;!vf&!%fg;S:<!vc'!u6$Q6h!vU5:!vU&8!vU&=!vU+A!zT&8!vX]9p!zW+O<S:>!v^?AO5S:?!v^6BQ!,7O?B!%3\$!,7-$!u{%S:@!z11E!vI&<!vI5S:AO2S:BO2S:CO2S:Df1Q6hQ:>Q:Cf0!s1$?Q:Bg02oLS:E!u38!y<%AQ2@p+044f9Q4>O:!sb$@Q:AQ4|Q31!%,<&CQ1Cp-0f0Q3pQ5u!s%%n0112T!%/l-i2U1e!x+$UQ1NQ22f0O6Q5ug030[S:FQ::f0O2i2V2H!$aR$V!$eN$S:G!ut%f;f1g031:S:Hf1Q2@Q2AQ4>f0O5O2i2W2Hr!t-$W!s+$0!$Y5+O4i2X4HDI!s~%Xi2Y3Hms!s3$Y!#6f$i2Z4__rc!s4$Z!sg$Yi2[4Hinv!s4$!$kI%n211100001012!s/$0!#:#$Si2\3Hf!tP%\!sSE]2H!#YX$]!sRC!#35%!sL&0!sL-123!sL$212Ui2^4Hsok!s4$^i2_3Hfb!s3$_i2`3Hv!s3%`i2a5Hpin!ut%ai2b4Hsc!$xV$bi2c4Hsc!sy%ci2d3Z3!$y&$di2e2H!'7w$!#:}$1RQ4~O1g032ES:IQ50!$$;5!'N^%S:JO1S:K!$$;+:J!s>%L!$~t<dO2S:M!$~t,dO2Q6T!{S+!y1$N!$~i0d!$ku3:O!$ku0S!#y~/5S:P!#}2;!#|uW!$~iV7N!$x-/O6!$5'+!$6TPO!$<|F!$l?/^O1O3!$O:&:QO7S:R!tL+!$VsY49!$KF,!t_G!$me&S:SO7O8!$#UBS:TQ1!$}A%f0Q1VO3Q!%%L&Q1TQ7U!$>f$!,Qb$Q1!%Xo%f!$?#%2!xs$!xu-!x{'OS:Uf0!%6H+fO1O1S:Vf;p+03`!$#}&i2f!$n%$3!s7%fi2g!s7&!#C;$gi2h!s7&!%%h$hi2i!s7&!uE%ii2j!s7&!uP%ji2k!s7&!$om$ki2l!s7&!$%>$li2m!s7%4!}U%m!s+$!$$w&2!%&^'Q60g033ZS:WQ4dQ50!$$a%!vF$O1!$mO&!$m>,4p+03_Q!%7gY!s5$!vR+\!vR%XQ!%8#1O3Q57O3!#HX':YO3S:ZQ!%7?+!$mC'DQ!%4=+EQ8oO1S:[O4S:\Q!%7j,Q5>g034bQ4Sg035jQ4dQ:[O2S:]O2S:^!%4U,:_!#kw'3S:`O3S:aO3S:bQ!%-5,Q5wQ:!$q;-:c!s9'!%-06:Y!%-0/:ZQ5CQ:aQ!%,}':cQ:cO3!s[4C!s[0:\Q:`Q!%,u3:XQ:Xf7Q!%,p$:X!{U+!w/,!,Z7$:d!%-#+!%,|e!#5H@!#4rE!~V-!}xAe!}x-!u9%!}7%f!}7/h!uZ%gO!#:=$!$6^f60Q:XQ63O2Q65!s1%!%,s/:XO2S:hQ1Z!sN'S:i!#3K$!s<,:O2S:jO2Q6=Q:hQ:i!s+$jQ6>!s/$h!%,M%:h!%,MA6@!xX%!#O}%:XO2!%,'$Q!%$e$!x@<6IQ6KQ6LQ!%#SNQ!%#L$!#:tW!#8cD7OQ!#7d$!xhC!%,+$TQ7SQ1Zf0Q1`O2S:l!w&%!#7a&!#7H1!s_$m!y1/k!y1%np+03eO2!y6-M!y<^!$~t/!s+$!$~q/!$~i-6WQ!$~\?!#6K]:d!#6<Co!$9y$:p!#A]%q!%#W%Q!%#H+Q!%#C+:oQ:[O2!%#;;:YQ:\!#4F0!#61'f0!#5y2:^O2Q:c!#5i6:_O4eQ!%#Q$:Z!%#Q+!$}{+!sM$!$~T':bO3O4S:reQ:rQ!%#G3:oO3S:s!sV&:_!s/'\Q!%#%%:t!%#%2:oQ:tO4S:ueQ:uQ!${~@!#;7f!'i;$:v!wyDwQ!$}$=:wQ!$|x=:w!x]&xO!$|x8:wQ!$|p=:w!#:u+O!$|m3:yeQ:yeQ6}Q:w!v7%76O3S:zeQ:zQ6hQ!$wg$!$wF$!$w'$7!'PD/!v',!'jp$:{O2S:|Q1ZQ:{Q1KQ78O1S:}O2S:~O2S;0!$wM$;1O2S;2O2S;3O2Q!$kK';3Q!$`o';2Q!$Ym';1Q7vQ6hQ!sg$Q6hQ:|Q:~p+01f!$X1~!$X1[:Q!$^fQ7!~]$}!$_M+!$G_H;4!$Wx-!#6J$Zf1!sp$!#6B-!s+$PS;5f!'aj&:nO2Q!#6D&!$G]m!%-</!yB0!$Wf-!#5z^{!}#C;6!$Xa$;7!v,$Q;7!$X89;6!$Xa$;8!sO&8!sO>_O2S;9!sO&9!$Xa9;6!$Xa$;:!sO&:!sx=8oO2S;;!sO&;!xl%2!}Y1;<eQ;<eQ7~Q;6Q!$7m$!$@TO8oQ:}O4S;=!$8</S;>O2S;?eQ;?Q88Q!$X<-!#5rf`!~m$;@!wqDA!$YF$;BeQ;BQ6hQ!$YA6!t`ga!t`%C!t`DDQ8BO4S;EQ3pQ!$Oj4;D!#78$;F!$Oj0;F!$Oj/Q8TQ;D!$Oe/8UQ!$OR,;DQ!$OD&!s1%!$OD3;E!$OD$Q!$O?,;DQ8[O4S;GeQ;GQ!$Nq+Q!$Nl@4=Q!$Nl'S;HO3S;IO3S;J!vE$!$No/:[O2Q8aO3S;KQ76Q;>!$N]'!wIbbO1O!%a-3O3S;L!$O\9Q!$OW%kO1S;MQ!$JZ'!$OW,!$OJ4!$OB'!$O:'!$O2'!$O&'!$Nz=:]Q!$J|=Q!$Jw&8oO1S;NQ!}IM;=Q!$Ac+O3S;OQ8sQ!$A?0!$@v-8yQ:[O4Q8zO3S;PO9S;QQ:tQ3cQ!$@53!s@$O4S;RO!$@5%Q!$@01;JQ;KQ!$@'';>!#`>%;LO2!$@$2;R!$@$$Q!$<9<Q!$<4-!}Ugc!y2;S!}U2TQ9=Q;QO1S;U!$=97Q9?Q9BQ;UO!$<w';VQ!$<T3!$$6+dQ;TQ;Q!#{3+!$<54;TQ9I!tD&W!#y<&;T!sd%9L!s@&XO!$;~Q!vWgd!vW9!vT2YQ!vL0;VQ!$<n?;Y!v/0!$<T4;YQ!v#-Y!s\&!uw9!$%i>!$<:0l!$<:&;ZO3Q!$:lK!#?3^V!vYD[!vY5!$;Y>;[!vY0!$;Y4;[!vY/[!s\&!vY3Q!$;Y1!yAgg!#;I$\!uiD]Q;U!$<c,;VQ!$<I?;]!ui0!$</4;]!ui/]!s\&!ui1!y<@\Q!y$%!$:GD!vFgi!vF%^!vFBQ;U!$;Q,;VQ!$;:H!tpgj!~SH_!w]0!$<A4;_!w]/_!tv%!w]4!uT+!$;vG!}B_n!uHD`!uH0!$<W4;`!uH/`!tj%!uH0!y}@h!y}&!$:o;;VQ!$:OH!xSgn!xSHa!v10!$;V4;a!v1/a!tv%!v12!$;V8!u:go!u:Hb!u:0!$<C4;b!u:/!tv&!u:-!xC@q!xC&!$:aL!uof41!uoF!ul0!$;h=!t^g2!wOHc!w-/cp+043!w-1!tz%!$<U2kO1S;dp!$<U-;e!$<UM!uWg3!uWHfQ;M!uW+fp!$=\>!$=B/!uT%!$=B6;e!$=B/lQ;d!$=B&kO!$=B1l!$=B';d!$=B0;g!#`I%!$=B%k!$=B,k!$=B$;dO3S;h!$=B%;dQ!$<Q$l!$<Q,!$<70lp!$<739~Q!$;M=:1!|9%!$9hI!$9N0l!$9N+!$6k;!$6Q0!tn$!$6Q'!$3t:Q!$3oBAp!$3o7!$2Y-Q!$2T$A!$2T+S;i!tr&!$2Q5!wZ$X!s+$!$2B%!s+$!$2:%!s+$[!$11G\!sLH!$1}i!s+$^!s+$_!s+$`!s+$a!s+$!$1y$ci2n3Hsx!s3$ni2o3Hn!$1O$of0O1n10212T12001021112U1112L!sU$T!s+$!t`%B!s+$!$9J&!&>N&Q!+i=%!&>I,1S!&FI&:F!$LhH3\!#UV%Z!y/$!#Dy,2:!t;$fQ!&=r$2S;j!&=-=O!$YKV[!$Rt$Y!&='41!'njF3^f!&L+N3c!t$%O2!%zQ'!vw9g0372S;k!v|3;k!&BG'38M!&i[^!$zf&3X!&ic%!s7,!#b}$1!'pR%3]O2S;l!&ie8!s['!sS+!$l/$!s4%O2S;m!&xt$Q3d!&iw7!+g2%S;nO1S;o!$8A+;n!s>%p!&/o~!&/o@!&6<%!uB,q!%Ke/!%zk;;l!&/tf!s+$?O4!&nI&XQ5F!w_%3]Q4_O2S;r!&nA9!w7&Q5FQ4_!#:8&!'Wi$;oQ!vq~!vqE8!#o`+!t`$!viCr!vioO@S;sg039\!&n2%!z|&g03:c!&ub?;tQ4FO4!&ni&XQ!s7&O2S;uQ4uQ!&Ki%!&Kc+!s7%3Q4yO2Q;j!&L#%4~!#5iI!+gf%3!+gf%!&K8Y`f0Q!&QP$^Q4q!&ZC5Q;!'IG$S;v!&K@+;w!#5A8!+gKN!&K@&5!$<`$S;x!&K@%!$4M$!&Je'^!&K137!&K13!&<5+O5!$$C%6d!&E@,@Q5@O4S;yQ!$8k0g03<7Q8AQ8?Q6wQ3^Q2=O3S;zO2S;{Q5eO3S;|O3S;}Q6D!u#'!&&<$@O2S;~Q;~!$7;/^Q6YQ;y!$%s+6dQ5CQ;|!$7p+6_Q6_O3eS<0!s^2!$7s-6dQ!tP$!#5h5!+N@$2S<1O1S<!%d/'hQ<!s>&3!}uN1!&5^$!%s[23=?Q1sQ!%s^$!wu%!}}&O4S<4!#{JAg03=]S<5!$CuT!%D<%!%se$!-mf%2S<6Q7XO3!%hX0!snApQ6PQ<6!%\N4!tdW!%Ed$!tj%<6Q4:!$Fb'!uDG<6!#4~%2=O2S<7!u?%!%J{+!#}mCi2p4__x!|J%pS<8!w|&!&v:&f1!%qj$<9f!+hY%7s!}@$2!sI&8PQ2gf2Q3^O!#tJ'f2!t^$Q8KO!$5q1!s+$pS<:f0!#N8$!#Ms%f>!#~Q/!'/&$g!s+$!'-W$i!s+$j!s+$k!#6W-!tx+Q6Z!#ug$!#v5$6YQ6wO2S<;!'%i$<<!#v8'<;!vM&=Q6[O2!$3h/!|s%{!|s1bQ5d!$A0+^!&H#0Q!&Gz'5}Q<2Q<3Q!&Dy&Q64Q!&DF-68Q6<Q6H!sM&!&7Q6!$7^:_Q!$7^$6y!#xT$!$6B;6{!$6:9!~e%b!uP1!&6O+!#384c!$5w+6d!$5w+!$5y-!sO$!#5N$;yQ;}O3O4S<>eQ<>!$5y2_Q6vO3Q!&6?:;{!#6>1Q;yQ!$G1+<?O3O3S<@!s,%A!$6J0_Q6vQ<AO4S<BeQ<BQ!&6H1b!&6H$<C!&6H=b!&6H$<D!&6H$<E!sG6`O2S<F!$a]$<G!sG6bO2S<H!$bK2<I!sQ525O2S<JQ1PQ1\!sL%K!$3q$<LO2S<MO2S<NO2fDQ6hQ<EQ<Nf@!s1$GQ<Mf<!s1$IQ<L!&6S$!sc$f9!&6H0<O!tF,!ur$Q5wQ7x!$8'5<D!sD-!$8'3<F!sD,5a!sD4H!sb-!$8$3!uY%!sb&@O!$7{5<PeQ<PeQ6}Q7x!v;&<Q70Q!&5D'!&53'!&4z'!&4i8@O4Q!&4\/<QO3S<ReQ<R!$8k%!&03@`!#;D&SO1S<T!#;D,S!s>%U!%j\h!&+N'g!$4wlQ<TQ!tnc_Q!&$I1!tnnO4S<VQ!&$I4!u,ffQ!%|o2k!vv~!vvViQ7jf0Q!%yZ,k!vwqWQ!%yZ4!u-f!%yZ7M!vz~!vzVmQ!%vK5M!v}qXQ!%vK4!v}n!%ey0S!v~~!v~VrQ!%sN6S!w#qY!%sN9Q7wQ8:!$AS$<Z!#W#$<Z!$@098:!$AS$<[!sO&[!sO>_O2S<!'GD%<\!$AS98:!$AS$<]!sO&]!%s65<^eQ<^eQ7~Q8:Q86O2S<_eQ<_!$@5%8=!$>p$<`eQ<`Q!$>p-c!#ze%e!%+#-<aQ4E!%e&%;z!%pa$<bO4S<cQ1T!sc/<a!$>8$<d!s?5!si/4=O4S<eO4S<f!#?J%gO2Q!%qS'!+{#%!#GM$hO2S<i!#GP$!#Hq$=!%qZ&<j!#;z5!,5H%S<kO1S<l!#;z,k!s>%m!%m9~!%m9<!%qZY:O3S<n!$lS&<o!$LEI<p!%qU7!vq%qO2S<r!$LL5<s!#>L/i!|cmS<tQ<lQ!wC~!wC@\!%qVQ!#Qo'!&I#'<u!w@Kv!w@'a!#Qh'!zq-w!w=7x!#@s/iO3S<y!w@kO4S<z!#3L+!#QC$<a!#QC%{!y%&|!#QC+{!t},O2S<}eQ8TQ<aQ;z!%q?5<bO3S<~!$Hf+!~K%@!sE/=0!$Ht$<aQ=0!$Ht4<ceQ6hQ<dQ<gQ6hQ8DQ8E!yCeQ8JQ!%yh6U!#:mn!tseOQ!%w-6U!#:mo=1!xn65aO2S=2!$NB0=2!$NB3<a!$NB;!#8@$W!xL+!$NB6<d!xL%f!&&]&TQ<iQ<jO2S=!#NU$U!#bj%2S=4Q!'b<%3>AS=5!t5+1PQ<hO1S=6!#Vd$4=O3S=7O2!wHf1!$]NnOQ7[!#_f,!sM:<oQ<u!$l^E=!#^;$TQ7SQ7`!#>M$<rQ<w!#]Z0S=9!#]T$!#3C$2!yPkQ6hQ=4Q=7!w+f!#p6`:Q6PQ<7!#p-B=4!&|gg=!'_M$?g03?AS=;!{T,hQ3VQ!#:h~!#:hq<n!#w]&mO2S=<O3S==!#:v/!#:sI=>!#:s1Q<q!s{$!&,3:=?Q!#:alQ3Yg03@PS=@!#}-+VO2S=AQ1U!#|\'!u[%B!#xU+=@Q2hQ1Ug03@j!#}33;m!&z}%6EO<S=C!{L~!{LH;qQ6PQ=<!{LDB!{Li!s/%?O4Q1!'g3&<h!'g+-2gQ<hQ61O2S=!'g7$=Fp!+9q$g03AL!s[-IQ1;f!sO$GO2S=HQ1ZQ=GQ=EO2S=I!#4h$!s<+!s~%1m!#Kv%=JQ6=Q=HQ=I!sJ4!$~1,mO1S=KO2S=LO2Q6?Q=HO1!$~_@=GQ=G!#~0%=GO2Q=EQ=L!'&t82g!'&tD!sJ$Q!'&t72g!'&t9<hQ<h!sW&<hO2Q61Q=KQ6FOBO<O6f0O4S=MQ=J!#L95!,U@%S=N!'o6-=NO!'o68!#;:O!#4+5!#uAC!%:3W<n!#tL/!sSB6Q49Q==!#ty4!tIW!&SG$!tIP7Y!#tXK!s+$p!yX'TQ!&L<'^O2S=Of!'lu$f1Q2gQ=O!{V+!sQ%f1!%;Y+<9O!#tD7f0!|g&>O2p,1Sf<!#DDfS=P!~W%i2q3Hx!#3Q$q!zt&!'r@%O8O4O4S=QQ1TQ<}!}t$!#Bz%Q!#Bu1!#|0$B3Q2aQ2=!#vt$1S=R!#C+%!#Du%!#D`/;zO4!#Jg4eO3S=S!#Jg;!sE$T!#Jg+T!#EA5fe!#ZU'!$la+!sn$2<Q8YQ<b!s/&8B!s8'eQ8ZO3S=UO3O3S=VO4S=WeQ=W!$m02MQ!&<d'8_O3S=XQ8bQ<QQ86Q=Vp!$fF$!&<'6d!$kM%!&;v9!$kEs!&:}34qO1S=Y!s7'@Q!&7i%=Z!#nX+!s$/!v9$ng03BS!$+W%3VQ=YO!$I^,S=[Q8oQ!&--';z!s/&8A!s8-!&-@'=\!t?%]!sC$t!#[R%!sU%;zO4Q8uO3S=^Q=\Q8{O9S=_Q<A!$kn7!s@$O4S=`O!$kn4MQ4=Q!w_%!$kn$!we%93Q=V!$kf/=`!$kfG9NQ9=Q=_O1S=a!$jI<@Q<QQ9AO2S=bQ=aO!$jT'=cQ!%};B=_!$gK>9NQ9I!tO&!%dj+!%}%&L!s@&eO!$jTNh!#`j-=fQ!uP0=c!#u}%!&#T'j!%m}%=g!u?<fQ=f!u?/!$6w,h!{k&f!to$S=h!uY4=fQ!uQ,=f!sv&!uI9!$WL?[!%xWZi!$7}'g!$7}3!$7c'!$f=0!#@H&i!$Em7!yV,X!v|=9YO3S=j!vs<h!sd$_!$g;6!y4+X!vY-!%|D&!vY4!xk0k!xk0kQ=a!$ht,!tm+!$:B'!+be%S=l!tv<iQ=k!xk:!+eJ%3!+eJ$S=m!$KR,!xk&k!xk/k!sv&!u81!xc@g!xc[m!xc+k!xc=!v++9d!$=?6S=n!xn89;Q9bQ=a!$iR,!xh,`!ss$S=o!vp<lQ9!|]0!$e|,!%}a'!|C/!%{U&!vV4!tH2!%}X&!+b-%S=p!tQ<m!yE&o!yE0q!xV:!+d~%3!+d~$S=r!t~+!$g|&=q!xV/q!sS%!t~0!xT@p!%mYZ1!xT+o!xTF!v=%4!%iy;=s!x]8!w'0lQ9iO3S=t!vz;40Q9o!xM0!$f++!%|p'o!xM/!%{I%!vM2!sx-1!$a>%3!wt0u!wt94!+cn%4!+cn$S=v!tM+!$gS&=u!wt/u!sS%!tM-!wr@t!wr[5!wr'43!wr$S=w!wuG8!wu=x!}T9!vU'3Q9s!wO0!$e6+!$gg&9w!wO/!%zR%!v$0!s`%!$co+=Q9ug03CYS=y!uL$Q=6g03D[Q3V!uM&zO3S={!sh&S=|!$fe2!ss/!$fe-7!xM0}!%|<,=}!t9&[!th4!$cV+>Q9uQ!tc%6Q=6Q!tV%~!sV&!v^%!$eg$=|Q9yQ!%zs7!$b^,@f0!su&8!su'!sr+012TS>0!%z_2!%{?,?Q4i!se&7!t\+>1!sh'!uE$:>g03EXS>2!$Z8Rp,2H!%vm$p!%s@'Q4qQ<hf!%jH54!'Ak$2S>3!#Sn->3!#Snf!%ZrZ<nQ5sQ!#xH'!#QA@Q1!%]:&=OQ=OO!%Zq%!#g<$!%Z`fS>!$fR$?OAS>5!%{;S!xX&9!y?+!~G%8!#7;%S>6Q!&#CH>!#4k%<!#4k$>7!#3tZ=!#3t';!#8hK@!#3q;>8!#3q2fB!&#H@!,od%4!,od$S>9!|$+C!&#Ha<!uP+:!uP-!%{p:CO5S>:!ul$v!sN$!$C[%fD!&#P$>;!%{s;D!$Cz$><!%{v%S>=!v9%Q!&#J1Ef!|k$>!ve&!,pX;S>?!ve'!yG&:!~y,@Q!$ok+1!vK+BQ4iQ>@!vL];Q>@!vM&9!zL+!wy$!&&^$;vQ!&%q&S>B!uP0:;Q!&,G2S>CO2S>DO2S>EO2S>Ff2Q6hQ>AQ>E!$qI%5Q>D!$qI><fB!$qI%6f:!$qI'>BQ>CQ;v!%~:%;k!%~:-!%~7$3p!%~:7!vo$!%~50Q:FQ>=f0O!#s1$!%~&%!uS%f<f1Q!$r:2S>G!$HQ%>H!s/%i2r4HDI!#3a$!+XL$!$rN~!$rN~!$rN?!s+$d!sv$!%|i';xO1Q:IQ:X!%gK;:MQ:NQ:OQ!%{%=:TQ:Uf0Q;\!%u;$aO!$V0Rl!s+$!%t;=Q!%t6$:X!%t67:sQ!$`t3Q;{Q:aO3S>IO3S>J!$`Y/:o!$`Y$>KQ>K!$`Y1:o!$`Y/:sQ5CQ>I!$`Y+!sf&!%rB'>LQ>L!sk5!%q[/s!t]%!$V]%!w,$g03Fj!uN'{O2S>M!uQ&UQ1VQ>MO2Q5!+gn&!ux+;C!$$c'!}f+000!#=mG<8Q!$Z}4?!wsZ!$['3:p!$['-:o!$0f$>N!$\n/Q>N!$0c$:qO!$Z}2:o!$Z}/:s!%u/2!$Z}&:dQ:df8!%u/&d!#>s+:v!%tx,!w2-!#A+Y:eQ:ff0Q;^!%sCqd!%sC+d!%sC3dO2S>OQ1Z!sN'S>!-4$%!s<,:O2S>Q!%sC$>OQ>P!s+$QQ6>!s/$O!%sC%>O!%sCEdQ:!%,~&:d!%sC2!vc;!%sC^:kQ!%q>0lO1O1S>Rp+03fO!%q>~!%q>E!$`^&:x!$`^A!%j3$!%oz=!%m_$\!{91!%oz;o!%oz$>L!%oz1!sl%!%oz-s!$a%::o!#5R&yQ>JO3O4S>SeQ>S!$a%4:w!$a%'!%oy-!$`U%>T!$`U2:wQ>TO4S>UeQ>UQ!$]W7;6!$]W>;6!$]W>;6!$]W>;6!$]W>;6!$]W9>VeQ>VeQ6}Q;6p+03bQ<QO3S>WeQ>!$TH$!%nTB;@O2S>XQ1ZQ;@Q:}O2S>YO2S>Z!$H~$>[O2S>\O2S>]O2Q!$Y?'>]Q!$UR'>\Q!$Q_'>[Q<YQ6hQ!sg$!s/$XQ>Yp+01g!$O{e;4Q!%k_,>RO2Q!|e'!%k_~!%k_-;A!$O|$>^O2Q1ZQ>^!%i-:A!$O|$>!+zT%>_!sO>_O2S>`!sO&`!%jQ:A!$O|$>a!sO&a!sx=8oO2S>b!sO&b!%jQ7>ceQ>c!%jQ$AQ;>O2S>deQ>d!$PO%;D!$PO$>eeQ>eQ!$PO95Q1sQ;L!%>}0>fQ<bO4S>gQ!$P00>f!$PI$>h!s?5<eO4S>i!z8&jO2Q!$FO4>f!#<g%k!#}V$>l!#<j+k!$FO/>meQ8TQ>f!$FO/!$FA0>fQ!$F3&!s1%!#zJ3>g!uo$>hQ>jQ!$B>4>f!$B>$>n!$B>0>n!$B>3>f!$B>=>f!$B>'!s1%!tW5h!tW%iQ3pQ!#~/$>mQ!#~/<>lO1Q!#}u<!v5%!#}u'!#}g0>fQ!#}Y&!s1%!t\5i!#}Y8>fQ=VO4S>oeQ>o!#}2=;IO3S>pQ;KQ<QQ;>!#}2';S!#}2=!%iQ~!%iQ1!#|d;=[Q;NQ;OQ=]Q!#{Q$;PO9S>qQ>T!#{Q7!s@$O4S>rO!#{Q9!u~%!#{Q'!%hA+SO2!#{Y2>r!#{YG;YQ9=Q>qO1S>s!#{Y;=bQ>sO!#{N'>t!%csC>q!#{N>;YQ9I!tD&u!#c|&!%c{&9L!s@&vO!#{NQ!%Sffe!%LdF>wQ!vL0>tQ!#|>?>w!v//!#{|5>wQ!v#,>w!s\&!uw9!#{|A;ZO3Q!#zhB;]!u75!#zZ>;]!x@0!#zZ4;]!u7-!%bo&!u74Q!#zZ1!%]r^g!wkDxQ>s!#{U,>tQ!#{>?>x!wk0!#z|4>x!wk/x!s\&!uZ1!#z|A!wc%!#y];;_Q>s!#y],>tQ!#yO?;`!w]0!#yO4;`!w]/!%`M%!u%4!t:+!#y8G!w{^>R!w{Dy!wK0!#yq4>y!wK/y!tj%!uH0!#yqA!wI%!#xI;>tQ!#x;?;b!w90!#x;4;b!w9/!s\&!to2!#x;8!%ZSf0!#4mGz!w'0!#y$4>z!w'/z!tv%!u:-!#y$A!w%%!#wUC;c!vi0!#wU4;f!vi/!%\K%!tU0!s`%!#v`-;dQ!#w3+>{!#w3M!wEg4!wEH|!%^r,>|p!#x:F;dQ!#x&7>{Q;gQ!%][-!#wM$l!#wM;lQ!#w=3Q>5Q!#qi@>7!xC%!#p#I!#oe0!%]_,!#m$,!#lp<l!#lp,>Ff2Q!#hs&pB!#hk~!#hk~!#hkM!+U\$!%\,Ki2s3A1!#y:$s!sa$!%\:922!%X<222!%\:&;sQ;u!&\|2Y!#8A%[!$$6->}O3S>~!#h7,!%JG$!+l-$!%T{%1S?0!&[:,?1!sR,4=!+i5&!,5T$!sU&2O1S?3Q?0O4S?4!#FE'3S?5O3S?6!#i,/>}!#i,$?7Q?7!#h@/YQ>}!#i,/>~Q?1Q?5!$SS5X!#~c%?8O1S?9!#Nm&hQ?8!s>%:!$[A~!&hjW;q!&hj2!$[Z:!vJ%!$^G'!&el-!%UIl!#`G/>}Q?0O2S?;!wi'!&LU'!#`W0!wj$?1!wj1!xa+Q?9Q!w@~!w@[!$dd$?2O2Q5sQ;q!wHK?2!{{+!wH~!wH,3O2Q?;!w884!#di+>~!#di&!#cb+!sK$!#de'?6O3O4S?<eQ?<!#de2Z!~w&\!~w/?=!#dx'?4!s/'1Q!%FV%?>!#dx0ZQ?=Q?>O4S??eQ??Q!%FO1]!%FO$?@!%FO=]!%FO$?A!%FO$?B!sG6`O2S?C!%FO$?D!sG6bO2S?E!%FO2?F!sQ525O2S?GQ1PQ?!#4J%H!#\q$?IO2S?JO2S?KO2!+Uf$?BQ?K!%F9$?DQ?Jf7!s1$FQ?If6!s1$HQ3pf!#az5!tC$!uo$!#@+'3]!w00L!#h-5?A!sW&?L!#h-5?C!sD,!#h-4!uv$!sb'!#h-3!ui%!sD%?3!#h-6?MeQ?MeQ6}Q?L!vK&!%F_W?3!%F_2?NO3S?OeQ?OQ!%F_4:KQ!&zS7!#32L!%F04b!#gHl!tng!%F03b!#i8o!%F,4!u&f!%F,4f!vs~!vsV!%F,4f!vtt!%F&0!zhn!%F&/H!vw~!vwV!%F&7H!vzt!%F#0!vzn!%280N!v{~!v{V!%F#8N!#u$yQ1!&a_6^!#:#/P!#u9$?Q!#sE$?Q!#sn9?P!#u9$?R!sO&R!sO>_O2S?!,2s%?S!#u99?P!#u9$?T!sO&T!%F75?UeQ?UeQ7~Q?P!%F7$?VeQ?V!&_F&;!#tf$?WeQ?WQ!#tf-^Q6Y!#tH$?XQ!#t/-!s?%eO4S?Y!t:$Q6h!%4/$!$07e<pQ!%Ah1d!xLmS?Z!tqgvQ!%?D1dO3S?[!ttk!z7&!xV$!%iH&<=!#wR&?\eQ8TQ6Y!#wR;!wf$!#wR&!s1%!#tC3?XeQ6hQ!x/$Q6hQ!%9-$!#uv4^Q!%8n/?]O2!v`f=8Q!%6^-dO!%6^r?]!tt&!%3~&Q!%3y'^!%3y%!xyh=>Q=?Q!ximQ3YQ=AQ=BQ=C!u8'!sG%!%,j%!%,D$0f1Q!%%W$!$+V$!$z]&!s+$!$zV7Q1TQ?\!xR;1PQ<<!#{J=!%p?$!#{J9!z,%T!z,,!#{J5?Y!#{J&!#{H+!%mn&!$y{$=UO3S?^O4S?_eQ?_!#{V=!#{_+H!#GG$`Q8aQ?NQ86Q?^p!&|:$!$ym6_!&f<,nO1S?!$xn'!$yu~!s/-!+4I'?3!s/'0Q8k!#Ic+!s$5S?bQ!$yP4=\O3Q8uQ=\Q8zO9S?cQ?>!#|@7!s@$O4S?d!#|@:!v]%!#|@$!vc%93Q?^!#|8/?d!#|8G7xQ9=Q?cO1S?e!$xk>?NQ9AO2Q?eO!#|@'?f!#N+%!$vf'!1$b5Q!#qG-`Q7xQ?cO!$kF5b!xa&!1'/1!#wQ&7xQ9I!tw&g!#hU&!%nX$`Q9L!s@&hO!#|kH8:Q!ue0!u@5e!u@Ba!sj$!u@8!-gq%3a!u@98:Q!u8,8:!sP%!u0:!#nq>!t@-e!&oS,O5S?i!tC+1Q4o!#i?%S?j!#S$%!$skPd!$n='b!&2O922!&2O$?k!&2O+?l!$\m73gf1O2S?mO!&@mJ!wz+<a!wz=!sv3!wq0c!sa$!wq,!v=-!wZ'<a!wZ-<a!s\%!wZ4!tW&9<Q?e!#}9,!tW+2DQ9E!tW>d!sa$!tW,!&m8,!'xr'<!tW-!+&5%!tW3!#tv?QQ!xUZh!xU+f!xU4?lQ!'~[&!#~C:=fQ?e!#~C,!wd,`Q!+#P2!v30gQ9V!v30!&ia+!$xw'V!v3/!'~<%!v34!tE2cQ9Y!tE>hQ9X!tE0!$+L+!'vm'X!tE/!%$$%!tE0!wP@\!wP[l!wP+j!wP8^!wP>!uy0!'u{%3n!#4zAkQ9b!v&0!&fb+!$ws'b!v&/!s\&!v&2!$'k/9f!sx0!$'k+!'u8'f!sx/!$~<%!sx-!vz@h!vzZ40!vz+n!vz8j!{L?!uT'n!#|m%0!'tU-!ud/!$5A+!$w&'n!ud/!'yE%!ud0!s`%!$&x+!&^Q$nO1S?n!$go%0!$tQ1S?o!#~h2!sf2!$|u$?a!tH+!$|u&!#}N3!$&-,>Q!t@+1!$uk31!#}['?o!&]H/oQ?n!&J6&nO!&]H1o!&]H'?n!&]H/!zi&!&]E%n!&]E,n!&]E$?nO3!#~e%?nQ!$wi'!&cn,!$wi+3!$wi7!#;J%!'sG64!$n~%2!#=@0?Q4o!sy&2!sy3!'}L$!z3Q!$/Q$p!'|-%!$xW]5!st,!$xW=3!#xr&p!$xW-?!-6Q$!$uY+!%$iS!v1&4!v1+=wO<!$&^>9{!}][8!$r]'6!}]7!$u/7!/f+K!$+'7!$-6,C!#Aj+!u3X7!u3+5!u3-!$tN$?kQ!$sg7!$s^':!u<CQ={Q!$,Y'!$28,B!zs${!u,]6Q={!u-&4!$sK&?qQ!$sK'?k!$sK+?rQ!$sK1!u4%!-dW5S?sO2S?tO2S?uO2!$sQ$?qQ?u!$sQ'?t!$sQ>7!$sQ'1!$sQ,?rQ?sQ?k!si$7Q:9g03G[S?v!t^$6Q!$5=-8!#a6/wg03H9S?xQ?bQ24!vz$1!#vJ/f?Q24O!&\g$<!#vd02S?yO6Q:!'^X$!sC1!s6$HQ1<f0!#wA1!#47$Q?yQ>;f0O6i2t1A!}>$tQ!u$&!#<W&?wQ!th&!/-Z$1Q27f?Q25!t^+27O2S?zO6Q:9!tT&27!tJ/27!t@,zQ><f0O!#}|$tO4i2u2_H!sD$uQ!$uf&!$3n~!$3n~!$3nU!$33/!$y]%1!-'P'1p+03Qp+0!/x=$!#N:GZ!#N:%!1_i5p+03Wp+03!1_o]p+03Y!-50'!st'!#NB3!s>$!&h&F!1_~Me!vP$di2v3P!&kx%vi2w2P9!s2$w!w[+0!x%9i2x2P!st%x!x/7!sR1y2P!%1~$y!sR?!'{p$z3FR!#_r$zi2{3Pz!$ti${i2|3Pz!xd%|i2}3Pin!s3$}i2~5Pstr!$y]$~i302P!{@$30i313MO!s?$31i321T!s1$2i333MZ!s>%3!s9'43_H!uu$34i353HGR!s3$5i363_H!u7$36!ucD373_H7!sS$7!sSE83_H6!sS$8!sSE93_H5!sS$9!sSC!x-D3:3_H4!ss$:!sSE;3_H3!sS$;!sSE<3_H!y1$3<!sSE=3_H1!sS$=!uwE>3_H!s3$3>!sSC!s+$u!z,D3?3Hfl!xp$?i3@3HIN!t-$@i3A4HOUT!s4$A!u>EB5H!zA%013B!u@EC3HPB!sS$C!sSED3HHD!sS$D!sSEE3HPV!sS$E!sSEF2HW!sR$F!sREG2H!vt$3G!sREH3Hsp!sS$H!sS=i3I2RF!wB$Ii3J2Ch!s2$Ji3K2Cp!s2$Ki3L2Cw!s2$Li3M3Hol!s}$Mi3N3Hao!s3$N!weEO4Eout!sT$O!sTEP3Ein!sS$P!ubEQ2Lh!sR$Q!sRER2L!v5%R!sRES2Lw!sR$S!{+ET2HC!sR$!zn%;i3U2MF!s2$U!|8G!}`-!sL?!}YFV3HR!tY%V!sSC!wNC!sl$>!sLG!~G-!xB<W2Zs!sx$W!tFHJ!v/HK!sLHL!x/C!v{%i3X2MP!s2$X!w/EY2M!s^%Y!tRH!#6/Ci3Z3Hpb!sS$Z!syG!#6\@!sy%[3Har!sy$[!sSE\3Hsc!sS$!#E6?!{X%]4Elb!x?%]i3^3Eh!s3%^!xxE_3Ew!sS%_!sS=i3`3HS!#;:$`i3a3HRZ!s3$a!t/Eb2H!#8&$b!u>+0!u>;c3Hav!sS$!uq$!#F=&i3d3HRG!s?$di3e3HDI!s3$!+@3$Ai3f1X!s7$f!s7$Ki3g2m!#<7$gi3h4reg!uZ%ho").
Qed.

End Walk.
End FXG.
