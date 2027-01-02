(*         (Part D, unit E, E15 HCRC_STATE,           ): the P twin of        's                       on the dsl PLAIN image (D6P):
   deflate()'s HCRC_STATE (status 103), the model's HCRC_STATE in stages (hc_room .. hc_f, [hcf]):
   - [hc1p_blk] +0xc88 -> +0xd04 (no hcrc) / flush_pending (ra := +0xca8) / +0xcb8; [hc2p_blk] +0xca8 -> +0xcb8 or
     the early return +0xdf8; [hc3p_blk] +0xcb8 -> +0xd04 (the two put_byte, crc32(0, NULL, 0) walked through: crc32_z
     returns 0 before any frame, adler := 0); [hc5p_blk] +0xd04 -> flush_pending (status := 113, ra := +0xd14);
     [hc6p_blk] +0xd14 -> the block test +0xd24 (a0 = strm, a1 = flush) or the early return +0xdf8.
   - [hcrc_blkp]: all of it, to hc_pc (snd (hcf h X)) with DI at fst (hcf h X). It takes gzhead's hcrc cell in the current memory (W1's P record facts give it).
   Kit from Defl6w_4p (D6P/Defl6w_2p's). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Defl6_1p Defl6_4p Defl6w_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6x_2hp () := KReplay.lz_vm "#$hrC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z!tMi8GzHeader9gz_h!s0$00C!t#V4D17b3D6P9DeflKit6p2DI!spe6Apip8DEFL_K6p!svj9!sv$FR!swb8!sw$_1p5HREGS!yG25Logic2eq00C8!wpVPropExec4getrK!znD!|'>1Z!{|/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!skZ8DSLayout6p_strmC!},s9ds_gzheadC56Stdlib6ZArith6BinInt1Z2lt!v~@1!s`>e!sB<3ad!tA=3po!vP[6MemRel4cell!{H\2DP5DPImg5psegsK!#5e:3nat!yv4!sE2!v==6moduloC!#4zn8gzh_hcrc!}H83and00!w==opp!yxt:ds_pending!t&tC!t&,_buf_siz!z0==mod_pos_boundI!~s=0!x?<4list01I4!t1&9micromega:ZM!s1';!tF%!uV$!#<9=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKi!vP4!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205!spE7K!uNA1!v5<8B!u#&C!x~@CZ!sT$Checker_soundK!#;v:1!w+=bool!zZ?!sF$1!tZA=!tZ0C!yt<4find!#7$Y7BitsLib2BR!#B+jF!#8y=mul!#3^s>ds_lit_bufsize!u=kRZ!#=Vwwindow!t%t7ds_prev!t#xhead!t#x!#A\{w_!xy[!t%@<ds_hash!t+$!#Gm9x00I!#GmU6CatSim6msteps!#HYbmkst!{o`6Segs6p7s6p_romC<!sr^:Defl6x_2hp3FXG4Walk7hc1p_pcC!#A07not!#4~Y9!#I?$Tac6reg_in!#>]A2!#7IA2!#6Va6BR_out!#Jpb;dsl_scalars!src:dsl_arrays!|/g9TreeM!s0$tree_len!tqd9dsl_pendA!#Jw`9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!#Gp-!{%<!#[G&2!uta5cell!xBd8p!#;Bm6ZIface7arr_len!sysget!#UZeprev!smfhea!z8\Z!#3F&z!#3Fd!sr'9zsl_inpu!#9X`<DeflBlkApi6p8zsl_outA!#CDi6RZmisc!stj3CST!ubm5rod!#aXf!ti%GDo!#H=<sub!|%n3arr!#B1s8cs!yc&!#Yp;of_natC!#5<;length!tht:cs_out_!#G|v<cs_avai!{[$!#A:76eq_ind!y=j<region_fact!~_d6zp!#@b^!sm'5zp_in!uWj9dsh_flush!swj8!#>1$_i!#S~5;ZifyClasses;rew_iff!y=$!x72Peano2lt!siB5mkrel!#VJ;3nat!#a>44Znat5Nat2Z6inj_l!|/=3fs!sC-5Lists7ListDef3nth!#Wl<prod!#pua!#5Q/3ZRFK!t<A1!u==snd!#lp@;bv_unsigne!|Gf6Apip4dp_S!srj7d!#m-\!su65d!|Ni!ss+za!#>Ydp_zalloc!teof!tec8zp_zfre!#[b`!#vD'9frame_img!#UY8or00C;!t8Z2DP2Zd4DS6p<ds6!#I_'!#I9`:fields_nth!#Ehb:dsl_l!s1$!#L~gvals!#5w'!#4K$4List9nth_error!#>X;8eqb_spec!#4p;7reflect!#pV>eqb!sC=ltb!#=578!#=5$_rK!#6W96Forall02I!x#Z!#Wo$8sidecond00C!sobc_de!#YOf3mkE!#7K<app!t0d6NoVa!#Q$[!sn,2F0!udeF0'K!x1j5!soZ!$$+,4expr02!sok1!uQk1K!$5x?5Instr;branch_!sX%!#5$`<cell_read_at!#w>?2!#s]D2!#tOH!#~\<9mod_small!#x5E8!t_E3!t_I3!t<F5!#gp_3rdnC!z'd2ed!#];C1!$<R:?!s<26BvBase=bytes_le_to_Z!#7,B1!#6<`9scs!#6=i=!t`%_of_rev!#yR73a!|-^!t8,7pins_okI!#33i!$$QF3!{BE4!yffvv!v<d8vb_go!#9]f8f!spk7rg!sp$!#>r`6!#UC$00K!smh!|Ib7flat_ok!sla6sok!sk]!wr-!w$&!wre;symex!$+P$!#uutdfCx2hp!x0a9sym!$H1%1!yibsentry00I!t_k!#FMa3run!x1e!uK$!t_%!$KI=N00!#Vv@5bv_eq!|5bregs!|5f_reg!#47echang!#uH[!so-sr_pi!#x`[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#?1_!v2+_log!$9R9x01!#X:iHREGS_via!#Re79False_!$96\!y@,:!$'6$_su!#T=<7div_mo!$8o=div!$DB@neg!$DB$!sM+5omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!$<v?!$DR/!#IPD5Psatz06!sOK4!#BQ=3Pol!$S8A!t_L2!u\N!sRO1!#N|?!#LQF7!#EKD!$DJE6!#`\75!{H$!#:M[!#F3,6szwrap!#]d<lt!#]dA8BoolSpec!#Ca[!#IJ3;!sok<!#UWS6!tIk3!#`0;tra!#9qb6s!$+=$!#q5<9is_nonneg!#rF59SatDivModCZ_mod!sP&!sW'!xz;>pow_pos!sNC:pow!sJ&".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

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



(* ===== deflate()'s entry at status 57 (GZIP_STATE) ===== *)

Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the model's HCRC_STATE in stages ===== *)

(* hcrc set and no room for the two crc bytes: the state is flushed first *)
Definition hc_room (h : gz_header) (X : deflate_state) : bool :=
  negb (gzh_hcrc h =? 0) && (ds_pending_buf_size X <? ds_pending X + 2).
Definition hc_x1 (h : gz_header) (X : deflate_state) : deflate_state := if hc_room h X then flush_pending X else X.
(* the two crc bytes, then adler := crc32(0, NULL, 0) *)
Definition hc_cr (Y : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm Y) in
  let s := put_byte (put_byte Y (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
  set_strm s (cset_adler (ds_strm s) crc32_init).
Definition hc_y (h : gz_header) (X : deflate_state) : deflate_state := if gzh_hcrc h =? 0 then X else hc_cr (hc_x1 h X).
(* status := BUSY_STATE, then flush_pending *)
Definition hc_f (h : gz_header) (X : deflate_state) : deflate_state := flush_pending (set_status (hc_y h X) BUSY_STATE).

(* ===== E14's P walks this file reuses ===== *)
Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_fpn := (Defl6_4p.call_fpn ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS).
Lemma land255_mod : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

(* the stops of this file's runs: the two HCRC joins, the block test, the early return and flush_pending (crc32(0,
   NULL, 0) is walked through: crc32_z returns 0 before any frame) *)
Definition dfCx2hp : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xc58)); (addr! (AddrP.f_deflate + 0xca4)); (addr! (AddrP.f_deflate + 0xcc4));
       (addr! (AddrP.f_deflate + 0xd98)); AddrP.f_flush_pending] [].

Local Ltac runh pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx2hp fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ===== +0xc88: gzhead's hcrc; with it, room for two bytes or a flush first (a0 = strm on entry) ===== *)

Definition hc1p_pc (h : gz_header) (X : deflate_state) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrP.f_deflate + 0xca4)) : word)
  else if ds_pending_buf_size X <? ds_pending X + 2 then ((waddr! AddrP.f_flush_pending) : word)
  else ((waddr! (AddrP.f_deflate + 0xc58)) : word).

Lemma hc1p_blk : forall regs m1 m X G h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> 0 < G -> G + 72 <= 2 ^ 64 ->
  cell DPImg.psegs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R (hc1p_pc h X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (gzh_hcrc h <> 0 -> ds_pending_buf_size X < ds_pending X + 2 -> getr R 1 = ((waddr! (AddrP.f_deflate + 0xc48)) : word))
    /\ (gzh_hcrc h <> 0 -> ds_pending X + 2 <= ds_pending_buf_size X -> getr R 11 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  ltac2:(KReplay.run1z (kr_t_Defl6x_2hp ()) [] "#17}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1AQ1Ag003ng005OS1Bg005mg007FS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg008PS1Dg009`S1Ef4f3f2O<g00;1S1F!s],5flush!s[$f6O5g00<=S1G!tx%<WS1Hf7g00=YS1IQ!v#$><S1J!um$!v:$KO1S1Lg00>ZS1Mg00?6S1NQ15Q1LO2dO3O2g00?YS1Og00@^S1Pp,1p!um%QO3Q1GQ!uW$AeS1Rf5O1f4O3g00C@S1Sg00C\S1Tf5!sm$D:S1Ug00DVS1Vf6Q!tW&!s%%1Q!wH%WO1!s$%S1X!s\$E3S1Y!sR'!wr&Z!s6$!wg$[O2S1\!sP%PS1]g00FSS1^f9Q1Vf7!t3-1!wv+_!s,%`!s\$G[S1aQ!s%'g00H:S1b!sH%cO1S1dO1S1eg00HYS1fg00I9S1gf6O1Q1YQ!tZ&!yH$hO2S1iO2!wP$JOS1jQ!ug$Jj!sP-1!s%-!uE&k!s,%lO1S1mO2S1nO1S1oQ1gf7O1O2Q1S!s2&Q1nO2O2Q!t$$Q1Tg00KGS1pf:!sN+!s2$!sN6LcS1qf;!sN+!s2$!sN&g00NHS1rQ1g!sd%iQ!x|$NoS1sg00OKS1tg00OkS1uO1g00PWS1vQ!s3&Q7S1wQ1B!s3%US1x!s3'R3S1yg00RWS1z!s;'SBS1{g00SaS1|Q1|g00TAS1}g00TaS1~!yh%ULS20Q1BQ1TO2S21g00UoS22g00VVS23Q1BQ!sG&ZO2S24!}H$9O1O3S25O4g00W9S26O7S27g00WYQ!tQ&Q1}O2S28g00X;f0f2g00XmS29g00YGS2:g00YgS2;O2S2<Q1GQ!s9$ZGf0f2O2Q2;O3dg00[!tR$1Tf1O3O4S2=i204__ffpB2120i218__varmap!s8$1i225__wit!s5$!wM%TQ1iO2S2>f0i237__arith!sG$3i247liafas!sX%4O3!x@+Q1f!wt,O2S2?!xF%2?!s6$O2!sG&;!sG&!vM$9Q1Bf0O2!}m%f0!sJ&<!sJ&O3f<Q!#4QGQ1DQ1EfAf@f?O<Q1jg00[RS2@Q1^!~64!s+/!s%2!sM/!{s%2AO1S2BO1S2C!~i'!s?%D!s5/!s9%E!t:7!s/$2DO1S2F!sW3G!tk9!sO5Hg00\T!ut=O6S2I!vA1g00]^S2Jg00^;S2K!sV$O1!t@$!}}$S2LfAf@O;!vN%_[S2M!w2MBfAg00`eS2Nf@!|V$b@S2O!s2&cYS2P!s2&e2S2Qf@O1O?!yE$!#7I%fKS2Rf@O1Q2R!tj&!yf&!sG&gfS2S!sG%S!sG-G!yQ$K!s?%!uL'O3O2!#3@%iDS2TQ1=!s%$jg00i^S2UQ1^g00jbS2Vp,2fxfEQ1IQ1;!#7702!xz4!s/+l!wS,W!wd1!s;%XQ1MO3S2YfCg00kdS2ZO5Q!t<'0g00m0S2[f@fBO2fCQ2ZO5!uf&!#<090O5S2\!v0'<Q1Hf0!u'$5Q1L!t<&]O2Q1QO3S2^!uc%nIS2_!vC&1g!vC$1TO3O1S2`!#6f%CO1Q1VQ1p!s0%ZO2S2a!};&!t4$2!t4'J!{l$!t9&bO2!vQ=!{N+WO1S2cO1S2d!v@3e!so&fO3S2g!#@,$!s+%Q1jQ2`Q1UQ2a!tp&!t^;1!#>h$2h!tf+iO2S2jQ1OQ1pf!}K%3!t'16Q15O1S2k!#6:'nbS2l!w[$ojS2mQ2kQ2bQ!s/&i!s/&!tC+2B!t;&!s?311Q!~~%n!sG'1tQ2kO1S2oO3O3O3S2pO3S2qO2g010JS2rO3S2s!uR-f!}@$tQ1HfGf1O2!u3'i251rpB1125!{A%O2O2i261RpB0126O2f0Q!#57$2EQ2GQ2HQ!~a3Q2LfCfB!~@$Q!~;OEfDQ2N!y6$2O!s,%P!s,%Q!wc$!~#,Q2R!s?%!}z6Q2S!sB%!}u7C!}u7!tvSFfEQ2NfD!tv%!s,$P!s,%Q!xy$!tv1D!tv>D!tv;D!tv5Q!#3f,Q2U!wI$!~F&IQ2YfGQ!~Z1Q2[fDfFO2!s@&!tI%!~9%!}n$Q!}i/D!}i-u!}i&G!}i+G!}i+vO2Q!|U6u!|U$v!s\&!|U+!|0+H!|062kQ!zR+!zI%K!zI/!zD3!z?/!wsNHfGQ2NfF!ws%!s,$P!s,%QfF!ws4G!ws>G!ws;G!ws6!s{/H!s{>H!s{;H!s{3!xn>MQ2YfK!xn6HfJO2!s@&!xnAH!xn-w!xn&K!xn+K!xn+x!xn9w!xn$x!s\&!xn5L!xnHO!xnJ!vx+J!vx>K!vx;K!vx4!s]/L!s];L!s]1!wU>QQ2YfO!wU6LfNO2!s@&!wUAL!wU-y!wU&O!wU+O!wU+z!wU9y!wU$z!s\&!wU5P!wUHS!wUQSfN!vZ;O!vZ1g010j!#9:CQfPf=!#G~%120S2{!sY/fQ!sR'fPO8!sK%3<S2|Q1^!sB%fPO4!s>%4GS2}fPO1!s5%5_S2~!sM'p!sM,6iS30!tY+fQ!wi$g0181S31!sz%g0196S32!x+%31fQg01:?S33!#Uh$Q2LO3!v`$!x;%@!sr&0O1g01;MS34Q1?O1S35!xK$36!sP+!w5$1Q!s?%!#<|&71x!w?$7!w?,!#3e&!v,2R!v,+Q!v,$Q!v$%!s=$fQ!uY$Q2}fQ!u{$Q!uv%R!sV&!sC$!uq/R!uV+!sf$Q!ug-RQ!ub4!u;/T!u;4!u65!|I>VQ2YfT!|I6QfSO2!s@&!|IAQ!|I,37!|I&T!|I+T!|I'38!|I837Q1UQ38!s\&!|I5U!|IHX!#:hJ!x31!#N&'fS!x3/U!x3$T!x3+T!x3/U!sV$T!x35U!wz+U!x33U!x3AW!x3G!tl+V!tl$U!tl+U!tl/V!tl$U!tl5V!t[+V!tl3V!tlAX!tlD!yw>ZQ2YfX!yw6UfWO2!s@&!ywAU!yw-9!yw&X!yw+X!yw+:!yw99!yw$:!s\&!yw5Y!ywH\!ywK!wi$X!wi$W!wi+X!wi/Y!wi$X!wi5Y!wX+Y!wi3Y!wiA[!wiE!tW%Y!tW/Z!tW$Y!tW5Z!tF+Z!tW3Z!tWA\!tWB!y@>^Q2Yf\!y@6Yf[O2!s@&!y@AY!y@-;!y@&\!y@+\!y@+<!y@9;!y@$<!s\&!y@5]!y@H`!y@K}f[!wT/]!wT$\!wT5]!wC+]!wT3]!wTA_!wTC!tK+^!tK$]!tK5^!t:+^!tK3^!tKA`!tK@!xw>bQ2Yf`!xw6]f_O2!s@&!xwA]!xw-=!xw&`!xw+`!xw+>!xw9=!xw$>!s\&!xw5a!xwHd!xwK!wH$`!wH$_!wH5a!w7+a!wH3a!wHAc!wHA!t62b!s}+b!t63b!t6Ad!t6>!xV>fQ2Yfd!xV6afcO2!s@&!xVAa!xV-?!xV&d!xV+d!xV+@!xV9?!xV$@!s\&!xV5e!xVHh!xVJ!w3/d!vz+e!w33e!w3Ag!w3?!sh%f!sy3f!syAh!sy<!x+>jQ2Yfh!x+6efgO2!s@&!x+Ae!x+-A!x+&h!x++h!x++B!x+9A!x+$B!s\&!x+5i!x+Hl!x+K1fh!vv3i!vvAk!vv=!sf%j!sfAl!sf:!w\>nQ2Yfl!w\6ifkO2!s@&!w\Ai!w\-C!w\&l!w\+l!w\+D!w\9C!w\$D!s\&!w\5m!w\Hp!w\Ml!vcAo!vc:fV!#]mOofnQ2NfmO1Q2O!s,%P!s,%Q!uI$?!#Qq$;oS3EQ1^fog01=3S3F!ti&!#k+'aQ1bO1g01><S3!#T^$NfnO1O2g01?OS3H!s:/O7!vs$!sy+@bS3I!sy'ZQ1cQ!sj&O!sV%Q!se&O!se9AiS3J!se7P!se1P!se-g01C0S3K!sj$Q!$&i&!vD&1SQ2Q!sS$6!sQ%D<S3L!sQ$!sH$!sD'!#UH%EFS3M!sA23!sA%FYS3N!wVMpfo!sg'<g01GgS3O!sK$!vY&!uy&!uA&!sQ'!y[-!#53?sQ2Yfq!|U6nfpO2!s@&!|UAn!|U-P!|U&q!|U+q!|U+Q!|U9P!|U$Q!s\&!|U5r!|UHu!|UK!y8$qQ!zm;!y='Nfp!y=/!s5&!y|/rQ!z^;q!z^1q!s`6!zY:!s`0P!s`0!zT$r!zT9q!zT&Q!zO%r!z4+q!zO&Q3M!s<2!#8#$!zENsfr!sb'<Q!z@-q!z@%!s,$!u$$!sL'!z@1!us+s!vU<r!vU1r!vU3s!vU<!s`0P!s`0!vU$s!vU9r!vU1s!v?+r!vU-!s<1!vUTtfs!sb'!vU0r!vU%!s,$!u$$!sL'5!}mHwQ2Yfu!}m6rftO2!s@&!}mAr!}m-R!}m&u!}m+u!}m+S!}m9R!}m$!s\'!}m5v!}mHy!}mPu!yR<t!yR1t!yR3v!yR<u!yR1u!yR3v!yR9u!yR1v!y<+u!yR-!s<1!yRTwfv!sb'!yR0u!yR%!s,$!u$$!sL'5!}#7w!uq<v!uq1v!uq3w!uq9v!uq1w!u[+v!uq-!s<1!uqT!{H$!sb%!uq0v!uq%!s,$!u$$!sL'5!|CF{Q2Yfy!|C6vfxO2!s@&!|CAv!|C-T!|C&y!|C+y!|C+U!|C9T!|C$U!s\&!|C5z!|CH}!|CPy!xn<x!xn1x!xn3z!xn9y!xn1z!xX+y!xn-!s<1!xnT{fz!sb'!xn0y!xn%!s,$P!s,%!sL%5!{_0!u5${!u59z!u51{!tw+z!u5-!s<1!u5T|f{!sb'!u50z!u5%!s,$P!s,%!sL%5!z{Cp+01@Q2Yf}!z~6zf|O2!s@&!z~Az!z~-V!z~&}!z~+}!z~+W!z~9V!z~$W!s\&!z~5~!z~Gp+01B!{%K!x8$}!x89|!x81~!wz+}!x8-!s<1!x8S!w=$f~!se'!x;0}!x;%!s,$P!s,%!sL%5!zH-LQ1^!sk$!tU+~!tk,!s?5!tnWA!y2&!sh%!tq0~!tq%!s,$P!s,%!sL%5!z+EDQ2Y!wq$!z/6~!tF$O2!sF,!z5A~!z5-X!z5%!sa$!z8'!s3+!z;$Y!z;9X!z;$Y!sb,!z>4p+01C!zAKF!zAK!x1'B!wp'!us%!x40C!sB/B!x7ZD!sp$!sk-!x:/!vA'2O!s0+P!s0+!sX+5!z7+!te$D!te/C!teZ!tj%!sk-!te3C!te+C!te+C!te+C!te%!z'AH!z'&F!z'5!sj$!tV$!z-%F!z-E!tO'!z1'Z!z1,F!z1/F!z1+[!z19Z!z1$[!sb,!z18G!z1KJ!z1K!x'$F!x'/E!x'Z!tF$G!sk&F!x'6F!x'+F!x'+F!x'+F!x'&!tGUI!tL$!sm&G!tG6G!tG+G!tG+G!tG+GO1O5!yJAL!yJ&J!yJ9G!tT$!yJ%J!yJIG!yJ-\!yJ,J!yJ/J!yJ+]!yJ9\!yJ$]!sb,!yJ8K!yJKN!yJK!weQK!v5&!w3$I!we$1jg01I2S3^!to&Q1j!sz&!s6+Q30g01JBS3_!t1@!t#&JO1O8p+01L!si%!{$%1!s3$g01KMS3`!s\'O2S3aQ1DO!#c_2p+01M!#r?@!yp1K!yp+K!yp+K!yp+K!ypEP!yp&N!yp9!vZ$M!yp%N!ypIK!yp-b!yp,N!yp/N!yp+c!yp9b!yp$c!sb,!yp8O!ypKR!ypG!sD%f0Q!y+%M!y+2N!y+'Q!y#IM!y#'!we$N!y#/NQ!xm=P!#x-B!t`,O!t`RN!t`'!y=$O!t`/O!t`>Q!#tK>!zM1O!zM+O!zM+O!zM+O!zMET!zM&R!zM9!t%$Q!zM%R!zMIO!zM-d!zM,R!zM/R!zM+e!zM9d!zM$e!sb,!zM8S!zMKV!zMO!x^,Q!x^RQ!x^'S!u+%!x^-R!x^>T!#z'B!tNKR!tN'T!v<%!tN-S!tN>U!#v`<!z+1S!z++S!z++S!z++S!z+EX!z+&V!z+9!vU$U!z+%V!z+IS!z+-f!z+,V!z+/V!z++g!z+9f!z+$g!sb,!z+8W!z+KZ!#5SP!xLKT!xL'V!vE%!xL-V!xL>X!#|-A!uQ$!sf>Y!#|-:!y21W!y2+W!y2+W!y2+W!y2E\!y2&Z!y29W!tZ$!y2%Z!y2IW!y2-h!y2,Z!y2/Z!y2+i!y29h!y2$i!sb,!y28[!y2K^!y2Q!wd$Y!wd>\!wdIZ!wd+Z!wd+Z!wd+ZO1O5f0!sZ2[!sZ+[!sZ+[!sZ+[!x@$!$VB'!#u1&!tb$!vC$2JQ1Z!$WN,2S3j!wy%!sX0O!sX-!$Wz6!#b0&!sM-S!sM2g01KjS3kg01M9S3l!tp&\O!v9$!s5$!sW&1S3m!t'/1Vg01NSS3ng01O3S3oQ1Bg01OSS3p!sm/O2O1S3qg01PoS3r!sA/S3sO2Q1VQ3nQ!sf$Q!sa%!tA'O2S3tO1S3uQ!s_%!s?/v!t\&UQ1TQ!so%UQ3uQ3q!y+,!#R>Ba!|G&_!|G9\p+01^!|G%_!|GI\!|G-w!|G,_!|G/_!|G+!$^[83w!uA$x!sb,!|G8`!|GKc!#KrI!zM5^!tI$!z;=_!z;I_!z;9Q3kQ!z1+_!z1%!yz2!y03!sO'!yk%yQ!yf+!%,s$3zO2Q!y02z!y0,y!y00!uH8`!uHI`!uHF`!uHK`!uH,{!uH,!s<$S3|!uH5|!uH,{!{PKe!{P&c!{P9`p+01b!{P%c!{PI`!{P-}!{P,c!{P/c!{P+~!{P9}!u?$~!sb,!{P8d!{PKg!{PW!xf$b!xfIc!xfFc!xfKc!xf+40!xf,!s<$S41!xf4!s9$!xf%40!{->P!vQ'!twCd!twKd!tw,2!tw,!s<$S43!tw53!tw,!z]Ji!z]&g!z]9dp+01f!z]%g!z]Id!z],44!z],g!z]/g!z]'45!z]844Q1UQ45!sb,!z]8h!z]Kk!z]W!x=$f!x=Fg!x=Kg!x=,6!x=,!s<$S47!x=57!x=,6!z42!tN/h!tNKh!tN,8!tN,!s<$S49!tN59!tN,8!ycGm!yc&k!yc9hp+01j!yc%k!ycIh!yc-:!yc,k!yc/k!yc+;!yc9:!yc$;!sb,!yc8l!ycKo!ycM!wl/j!wlKk!wl,<!wl,!%Ak$4=!wl5=!wl,<O!#4H1!t/8l!t/,>!t/,!s<$S4?!t/5?!t/,>!xsD21!xs&o!xs9lp+01n!xs%o!xsIl!xs-@!xs,o!xs/o!xs+A!xs9@!xs$A!sb,!xs720!xsJ23!#3XO!wM8n!wM'!wJ,!s9&!#?^2!sE'o!sE&!#?j%!sx4!sF&!s&$2!sf5!uT&!sf<!sF'!#5I$!xR?5!xR%23!xR820p+022!xR$!sI&!xRC20!xR-B!xR+23!xR-!s3%!xR$C!xR9B!xR$C!sb,!xR84!xRK7!xRK!w+12!w+B3!w+,g01RMS4DQ1!#Iu/!tq$2!s;$E!#|[$26!$H0;f0!$G{'!wa$!t&$7i281z!tr$8frQ3jfEO6!st,5!$H~=j!su0!tX$O7Q!tr0O!t7+!tr07!$?51!th,!sW$6!sq%!tc&o!#Cz+fB!tj/6!$?{2!sN+!st05!tg7P!t6+!tg08!$7Y1!tg,!sW$7!tg0l!#>++f?!tg/7!$8G2!sN+!st0!u]&g01Ri!#t1B!%Bm'ra!#t>-,2HHO<!}w$!}z%D!sD$!yj$!sN&!%Sf-lO1S4EO1S4FO2S4GO2S4HO2S4I!si-Tp,1SO2S4J!s5$!$wq$!%J</!%L+32!#>n$!s$2S4KO2Q!t4%LO2S4M!t4'S!{m$!yo&!{g%1V!z$,3j!s^&O2S4N!ti/!x`+!s[,I!s[7O!s[1J!s[3!we'!#Ze%!#C;'2!sj-P!sj13!sj3!$[X,!s[,Q!s[0!%[['2S4R!s^&!s:'!vq4k!vT'S!s,%TO2S4U!v^&VO2S4W!t'/g01T=S4X!y<$!tf-!s8+Q3vO2S4Y!tj+Z!sb/UDS4[!sb+S4!#}L$VQ!s;+!|8&3m!v30]O2S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4d!#9H$4IQ4d!#8k@=!#8k%;!#8k88p+02:!#8k$;!#8kH8!#8k,e!#8k+;!#8k-;!#8k'f!#8k8eQ1UQ4f!sb,!#8k7<!#8kJ?!#8kI!vO%1jQ4MQ4c!vXAA!vX&?!vX9<p+02>!vX%?!vXI<!vX-g!vX,?!vX/?!vX+h!vX9g!vX$h!sb,!vX8@!vXKC!vXK!vO$1jQ4NQ4b!vXAE!vX&C!vX9@p+02B!vX%C!vXI!%R8,4i!vX,C!vX/!%R>'4j!vX9i!vX$j!sb,!vX8D!vXKG!vXK!vO$1jQ4OQ4a!vXAI!vX&G!vX9Dp+02F!vX%G!vXI!%K#,4k!vX,G!vX/!%K,'4l!vX9k!vX$l!sb,!vX8H!vXK!%K6J!vO%1jQ4PQ4`!vXAM!vX&K!vX9!tF$J!vX%K!vXI!%Hi,4m!vX,K!vX/!%Ho'4n!vX9m!vX$n!sb,!vX8L!vXK!%HxJ!vO%1jQ4QQ4_!vXAQ!vX&O!vX9Lp+02N!vX%O!vXI!%Gl,4o!vX,O!vX/!%Gr'4p!vX9o!vX$p!sb,!vX8P!vXK!%G{J!vO%1jQ4WQ4^!vXAU!vX&S!vX9Pp+02R!vX%S!vXIP!vX-q!vX,S!vX/S!vX+r!vX9q!vX$r!sb,!vX8T!vXKW!vXK!vO$1jQ4ZQ4]!vXAY!vX&W!vX9Tp+02V!vX%W!vXIT!vX-s!vX,W!vX/W!vX+t!vX9s!vX$t!sb,!vX8X!vXK[!vXKZQ4]g01VJ!#Kid!#J{$!sN%O2S4uQ1U!s6'Q1J!%e#$4vO2S4w!w#%B!$|/N!uM$p+02Z!#QI%Y!#}z&!s0%P!s0+Q!s0&!%[0$!#Nv'[!$tKD!t,$!wB$!#RZ-!s8$!$il,!ss&!$jQ8!si4O!si>!$aw8!si4P!si3K!si+!$Z_6!sT'!$Zb+!sR$!sI$!sE-!$Sm+!sB5!{Z$!$FyP2\!t`%!sk,!$K`12!$'O'2!$'O'2!$'O'!sX$!zc-!#\iB_!}~&]!}~9Z!t`$!y}%]!}~IZ!}~-x!}~,]!}~/]!}~+y!}~9x!}~$y!sb,!}~8^!}~Ka!}~J!yk+]!{KI\!{K4\!z`6^!{K?]!{K4]!si9!{K=]!{K4]!{K6^!{K<]!{K4^!{//]!{K1!sB4!{KW_!t`%!sk,!{K3]!{K+]!{K+]!{K+]O!$}W:!t'$!w6?^!w64^!w66_!w6?^!w64^!w66_!w6<^!w64_!vr/^!w61!sB4!w6W`!t`%!sk,!w63^!w6+^!w6+^!w6+^O!$~8Ip+02c!#3Y%a!#3Y8!ug$`!#3Y$a!#3YH^!#3Y,z!#3Y+a!#3Y-a!#3Y'{!#3Y8zQ1UQ4{!sb,!#3Y7b!#3YJe!#3YRa!zT?`!zT4`!zT6b!zT?a!zT4a!zT6b!zT<a!zT4b!z8/a!zT1!sB4!zTWc!t`%!sk,!zT3a!zT+a!zT+a!zT+aO!%#:8!t%$!vI?b!vI4b!vI6c!vI<b!vI4c!v,/b!vI1!sB4!vIWd!t`%!sk,!vI3b!vI+b!vI+b!vI+bO!%#jGp+02g!}u&e!}u9b!t\$!}u%e!}uIb!}u-|!}u,e!}u/e!}u+}!}u9|!}u$}!sb,!}u8f!}uKi!}uSe!yg?d!yg4d!yg6f!yg<e!yg4f!yK/e!yg1!sB4!ygW!w`$f!sk-!yg3e!yg+e!yg+e!yg+eO!%$c6!t#$!u\<f!u\4g!u@/f!u\1!sB4!u\Wh!t`%!sk,!u\3f!u\+f!u\+f!u\+fO!%%2H2k!|C&i!|C9f!tZ$!|C%i!|CIf!|C-~!|C,i!|C/i!|C'50!|C9~Q1UQ50!sb,!|C8j!|CKm!|CK!xz'i!xz<h!xz4j!x^/i!xz1!sB4!xzWk!sp$!sk-!xz3i!xz+i!xz+i!xz+iO!%%q72k!tj/j!u-1!sB4!u-Wl!sp$!sk-!u-3j!u-+j!u-+j!u-+jO!%&-F2o!{$&m!{$9j!tX$!{$%m!{$Ij!{$,51!{$,m!{$/m!{$+2!{$851!{$$2!sb,!{$8n!{$J31!{$K!xL'm!x0/l!xL1n!sB/m!xLZo!sp$!sk-!xL3m!xL+m!xL+m!xL+mO!%&422o!te/n!teY30!sp$!sk-!te3n!te+n!te+n!te+!%TR%!z1@33!z1%31!z19n!tV$!z1$!sI&!z1D!%TZ,53!z1+31!z1-!s3%!z1$4!z193!z1$4!sb,!z1732!z1K5!z1KM!t=$!x'-30!x'Z3!to$!sk&1!x'5!uz$!x'$!s0%P!s0+!sX+!%&4W34!tL$!sm&2!tG62!tG+2!tG+2!tG+2!$faC37!yJ&5!yJ83!yC$4!yJ%5!yJH!tM$!yJ'5!yJ,5!yJ/5!yJ+6!yJ95!yJ$6!sb,!yJ86!yJK9!yJK!weQ6!v5&!w3$4!%&4%!$|%$36O!$|%/!s6&!$mqK!uj$8p+037!sd%!zv%1!s3$!$hK<38!%%pM!tb$!yT%6!yT+6!yT+6!yTE;!yT&9!yT9!v>$8!yT%9!yTI6!yT-7!yT,9!yT/9!yT+!&5Q857!yT$8!sb,!yT8:!yTK=!yTG!sD%!%%p&38!xm29!xmR8!xm':!sd%!xm-9!xm>;!%%pK3:!t`R9!t`';!sd%!t`-:!t`><!%%pK!t`$!zM%:!zM+:!zM+:!zME?!zM&=!zM9!vi$<!zM%=!zMI:!zM-9!zM,=!zM/=!zM+!&6#859!zM$:!sb,!zM8>!zMKA!zMO!x^,<!x^R<!x^'>!u+%!x^-=!x^>?!%%pi!vF$!tN$?!v<%!tN->!tN>@!%%pI3>!z++>!z++>!z++>!z+EC!z+&A!z+9!vU$@!z+%A!z+I>!z+-;!z+,A!z+/A!z++!&6k85;!z+$<!sb,!z+8B!z+KE!#5SP!xLK?!xL'A!vE%!xL-A!xL>C!%%pD3B!sf>D!$}2G3!%MP'3!%MP'3!%MP'!vZ$!y2BG!y2&E!y29B!tZ$!y2%E!y2IB!y2-=!y2,E!y2/E!y2+!&6~85=!y2$>!sb,!y28F!y2KI!y2Q!wd$D!wd>G!wdIE!wd+E!wd+E!wd+EO1O5g01W[S5?!#CUB!$+m=!'#'&eO1S5@O1S5AQ1MQ1sg01XkS5Bg01YVS5CQ5A!sR&5AO1S5DO1S5EO!&x_$J!&iY$5FQ1JQ18O1S5GO2S5Hg01YnS5Ig01ZSS5JQ1BQ5CQ3nQ1Sg01[2S5KQ5AQ5F!&x7$Q5FO2Q5EQ5G!s7'!so$LO<Q1tQ1uO1Q!&}Z%Q!&}U%Q!&}P%Q1y!&{s+{Q1|!s%$}Q1~Q1!&|d&5FO2S5MQ22!s7'!t+$NO4Q26O7Q28Q2=!&{P$!&{D$!&{;%5Hf!s7%3O4!&zt%>Q31!w8%g01[TS5O!{+$Bg01\1S5Pg01\MS5Q!s<%O2S5RQ5Ag01\mQ1D!wl%2sp!wq1O6S5Sg01^;S5T!s`%Q1TQ1TO4S5UO4S5VO3g01^[S5W!sF&5VO3!y~%!$1~%!#^z%g01_8S5XQ1;f0O2S5Y!ws%5YQ4UO2O2S5Zf4f1f2f1!sG%[O2i292Hx!{;$9!s+$7Q1<Q5Z!{#0J!{#1!sQ$!{#$!zHa5D!z8%Q5!y:$5DQ!yv-1kO1S5\!ww&]Q5IQ!yd1Q5K!sY$\!yN'\!y_+!yTl\O2Q22Q!yFF]!yF>Q!yA'Q5PQ5R!u+$SQ!xM%^O3Q!xH,^!xH1!$V=+!x:/Y!x:%_f6f1Q5[!#4A%!x+/_!x+0L!x+:g01_b!wz3HPO!$xM$!$\h%g01`n!sK=!$YL,g01b=!sP84\g01cJ!sl9!$\p%g01dWS5`!ug&!ud&!s5'Q1\O2!t1$ea!smCfnS5a!sm1a!sm4h7!zwSp,2HFO:g01iGQ!$\d%!%Td&!$\'12Q!#bH%!s$&S5bO2S5cQ5bO2!sT6!s%3:!sc/!sk,!&EI%U!sh1!'$-7!sD-2B!st7!s$,Q5cO2!#=I$L!'#[:p+03S!%<2+<!#;n%T!&{:%5G!&|c$5eO2Q1O!yO$!%+A,!sU31Z!sU&f!sU$!ve,[O2S5gO1S5h!sd>JQ1WO1S5i!sl&jO!'${$!sT<2!$dA%S5k!sY&l!tv&!$A4%!&wgCp+03V!#A1%T!#A18Q!vB%2!sI,!#A1C!&d7,5!$PF+3T!#A1-!&d='5!$PF85mQ1UQ5n!sb,!#A17!&dCGp+03!&dFJ!w2/VQ!xgBWQ!xY$!xD7WQ!x-9WQ!wk;!sg2X!t&=X!t&:X!t&9!xmAZ!xm&X!xm9U!u'$!xm%X!xmI!&c,,5!$R[+3X!xm/!&c3'5!$R[85o!xm$p!sb,!xm8Y!xmK\!xmVZ!wH=[!wH:[!wH:!se2\!se:\!se7!x,A^!x,&\!x,9!sB$[!x,%\!x,I!&ar,5!$T0+3\!x,/!&ax'5!$T085q!x,$r!sb,!x,8]!x,K`!x,V^!w':_!w'7g01ia!s\$!#8v'+03]p+039O5Q1]!#ue$3^!$tY4!%lY$1S5sO2S5tQ5E!uT-5g01k2S5u!sf&_p!&wr$l;S5vg01mFS5w!&q='!tO'pp,1SO6S5xQ5DQ1JQ4SO1S5y!t&$R!sL$O!#`W%29Q1>Q!#Hk$5JO2S5zO1S5{g01nOS5|Q5zQ5vQ5D!~h%!sT$1BO1Q5|!sY$x!sA&O<!u[,_!u['5yO2S5}!tE0O5!${&%!s8%_O1!s3$!sb'aQ!sV$f0O5!w^$8f0!uL%!yp$6!sO,`!sO%!s|%5Q!v@+!&`j$5vQ!v62`!v6/~Q1dQ1JQ2CO1S60!to$!z$$`!v6%<Q29Q5{Q!uv+1d!uv:~!sA&!uv/a!uv'60O2S61!t,0!xA$nm!|;&!uu$TO2g01oOS62!|X0!sC&3g0202S63!sZ2O2Q!s:+!%G'%2Q2:Q!sl2!&`i&!~fA!%A/%3!%A/4:Q1<f!'?r42!#B=/2c!#Au2S64!#?;$65!sj%g020OS6!#rB&f!~n/f!~n&O!t681!$}`2!s>%4E!tB3!tJ,7!tJ&8!'Az9!#D0$!'Aj269!s]&:n010!s#$20000!s401!vE,!#5bC!%D',6!#`o,!%D'-3!%D''6<O2S6=!#5e56;Q1UQ6<!se,O2S6>!#5h5!%D1J3!%D1H1!uD0!$?-&S6?g020lS6@!sC$f!sF&cO!'QD%6A!s>$G!'Pt%!sY$Bi2:4hc3!t'%:Q!sb&T!sP+Q1ff0!'Qc%TO3!~\%!#Qy%1TO2S6C!t6,f0O6p+03Wp+03VO6!si%!s8$!t>&D!#3m$p+03X!#3h/hQ1V!z2$Q1`O2S6EQ1e!#3u':p+03]Q1Tf0!#3s-g!sZ&e!sZ$Q1eQ1TO5g021JS6Fg021kS6Gg0234S6H!t7'g024;S6Ip+03jg025@S6JQ1BQ2mQ1Bp,1S!s0%Q5g!s9'!$bE%!s=%!%&c'!sC%!u&%tQ!&2_$!s$'g025]S6K!s0$6eS6Lg027iS6MO4S6NO3S6Og028nS6Pg02:7S6QQ!'^1,!s%`5EO1S6RO1S6SO1S6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jQ!#:q$!uG2!sC%kO1S6lO1S6mO1S6nO1S6oO4S6pQ2mQ6GQ6PQ6oQ1`Q1eg02;@S6qQ1TO1O4S6r!sJ%g02<IS6sQ2;g02=RS6tQ!sL&Q!sT-uQ1tQ6GO1O3S6vO3S6wg02>DS6x!z2+!#:K'f!s'$f7!{g%!xC&B!z~,gf0!{c+!#[K$1B!#ZQ2g02?OS6yQ!&@w$S6z!#Z[Gg02?mS6{!sx$3O2S6|g02@PS6}Q6|!#ZhAi2;4__x1!ti$;S6~!~A-!u%%112;S70!#=G$hO1!']\&<;!']\%_de!'^I$<Q1!u}%!%7_%2JQ5GQ3n!yf$O2O2S71O2g02A7S72!sP%71!v,<Q!uv,g02AZS73!u{9!v:AB>S74Q1BQ6|!'b9&XO2!|f$BaS75Q!'bT%4Q1;O3S76!vP&S77Q34Q1|O1Q!tHVQ21Q22!wG,S78!su'g02CHS79!szX75!sz/:!sVA6|Q22Q!uI+O7S7;O8O8!x|;!xt&7<!vE$UQ1Vf0!vM$Q1\O2S7!#np$Tf1O!%HG+f2O2Q1Sf!sJ%!#m?&!#9x,;S7>!yT&p+03ap+03bO3!y^%!yO%O3O6O8Q2T!xj$?O1S7?Q7!'L9'>Q7!s:$@g02ClS7A!}6&iQ1OQ1Vg02DmS7BQ!#7:$kQ!#75ag!#754Q6KO3Q6LQ6MO4S7CQ6jO2Q5yO2O1Q5EO4g02F2S7DQ7?f0O2S7EO!'pV'2FTS7Ff0O1Q7BQ7CQ6oO2S7GO3O2i2=2bs!w>$=O2eQ!#9]+Q6NQ6pO4eQ6FQ6GQ6OQ6rQ6vQ!#4,,6E!#:S$Q1Tf0!#<j6T!#3}4!#gM_1Q6}Q21!#gEB!tL'Q1TO3!#gP&!#gN$Q1f!s?$!#3$01e!#3$&HO2Q72Q1TQ7H!u%J!|X]!u@-7!uE?!%AJ'TO2Q2>O2!uJ1!z},!zu/7@Q!zh3Q7GQ1`!yK$1eO4Q!y<,Q!y71!#9|%2O3!#C=%!y37r!y31!#:N'Q6C!s{'B!sO$!st'S7IQ7IO3!sp4uO4eg02GQS7J!su%O2O6O6O6g02H2S7K!sU/!#<W%pQ6wO3O4S7LeQ7Lg02I:S7M!sB$!t,'iQ7C!'a$$6GQ6u!s/'r!sj,!#<R+7NO3O3S7Of0O4Q!tA+iQ7CQ7OO4S7PeQ7Pg02JIS7Q!#Fy%!#Fv$lQ5eO2S7R!#_}=lQ5fO2S7SQ5hO3S7T!sG6jO2S7U!'g3$7V!sG6lO2S7W!#U}1S7X!sQ52]O2S7Y!sr&ZQ1sO2S7[O2S7\O2S7]O2fEQ7QQ7TQ7]fA!s1$VQ7\f=!s1$XQ7[f<!s1$ZQ1sp+03dQ1MO4!s$'!tA,!um$Q!#5W'l!#5Wbh!#5WC^Q6jO2!w+17S!tT&7^Q6QQ6kO1S7_!sL4U!sL1mO1S7!{y$S7a!sO0W!sO1lO1S7b!su4YQ!s]%s!#LV+S7ceQ7ceg02JdS7dQ7^!wY&m!#Xa$g02KmS7!yH$fQ!#z#$7eQ5GQ6jO4Q2mQ!s=/1ZQ7_!s=55iQ7`!s=6kQ7b!sk6L!sT%1tQ7f!vw/S7gO3S7heQ7hQ7QQ1jQ4JQ1Sp!%Qp6!s%~!s%H5dO1!s$?S7iO1S7j!sLA!s$CS7!yQ$!|y$mO2S7n!x^$!#7'&5gO2S7oQ1SQ5gQ!sM%pO2S7q!sM&4u!v^$!{K&5FO2S7rO2S7s!sG'!&th$!{^'!si%tO2S7u!t8/p+03iO2S7vQ1S!#7l%J!#Vi/!#Wj/!s%~!s%]!#YD<!s$~!x2$wO2S7xO2S7y!#5R%zO2S7{O2S7|O2Q7QQ4JQ7m!#={$p-!#Hi$!#Iy;!#HR:!#>;97:g02M6S7}!sE7f3O6S7~O7S80!#I[+:!#G?Bi2>4__p!#MC$>S81!u+'!#G1&0O2S8!'t;$83!s:&!s3$4!#G6-!s+$>S85f0Q4Lp,!&AT$^!#G90!v5z~!#AM@!#M@14KO2O3Q!#M;/0!yj%3S8!#Ju,8!#MB+!#KWE!t'%!},$88!#L:&89!wEC!w=':!w=+f1!#Kl'!%`>'O2S8;Q1Sf!~7&8<!wB7=f0Q4J!wB:O4Q7QQ7qQ7|!s/$oQ7p!wVy!$0cFbO2!#O\/Q7~O!w5J21Q75g02MZS8>!xH01[O2S8?O3S8@!x5'!wEJA!{\05bf0O!{Y$!#7E%3`f1!t,&B!#Ot,!wB-Cf0Q4H!$&H&1b!{_~!{_L6|Q75Q!{9-!w#I8@Q22Q!{'+!vaKD!{$1f0!zx&Q1SQ8!|$%!vW7E!%q=$5b!vZ$O2S8F!vd;!{%&sQ7{Q7QQ4uQ7r!#Me%81Q!#4%$w!$-s'+01D!wL~!wLR!#4&%vO2!wTR!#3d$5M!wTRG!wT5v!wT&f1Q5F!wS9Hf0Q4u!va>!wI&uQ7z!wI$RQ7t!wI3!%jq+p+01J!#8Q~!#8QZT!#8Q&!|'7!#7[LI!#7[7T!#7['Q!#7N8Jf0Q4R!vD?!w,&yQ1s!s/$vQ7x!#b2F!vU<8!#>PMS8K!t4$S!#><'LQ!#>'0S8M!#^;$kp+03eO2!xP5!tvZ!#<aVw!|b,!uPDN!sX$=!#<9%w!{l1S8O!uM-d!uM1O4!#Q_4!%qt'2N=S8P!#Qa%m!#Qabi!#QaB8QQ6iO2S8R!#6]%RQ7lO!$5p&!#Jr&8PQ8QQ6kO2S8S!sO&S!sO>lO2S8T!sO&TQ5F!sO;mO2S8U!sO&U!sx>nO2S8V!sO&V!wp%2!#R508WeQ8Weg02OBS8XQ8Q!#R0%5JQ1BO2S8YQ5T!$Im%6iQ7lO4S8ZQ2mQ!s@0k!s@&[!s@4lQ5FO4S8\!s@4m!sZ&]!s@4nQ7wO4S8^Q1tQ8YO1S8_!#R=,8`O2S8aeQ8a!{T%eQ1seS8bg02PLS8c!xx&n!xxcj!xxBQ8_O2S8deQ8dQ7Qg02QVS8e!#\T%m!tU&o!tUck!zODfQ5Tg02R_S8gQ2:g02SfS8hQ!#uO$1[O3S8iQ2rO4S8jO4S8kQ1jQ!tx-!sh$Q!sc$Q8h!#uE&XO3S8l!s^&mO4S8n!yU$Q7Q!#S?&}!#C'%!$3r%[O!#lF%8o!#9aa!#M\,!#eLE!#9X15yO2O3!#=JO!tw&!#Mz&Q1Vf1!sn%!#=A5!#M|/`!#<Qo!#LeJ!uh+8?!#<:$!#qI+!#<,Ip!ui';!#<'%1!x-,!#;~6q!#LN/`!#;y3!#4,'1VQ7BQ8fQ6jO2S8r!ve&!t4%Q8r!t5,O2eg02TmS8sQ8fQ8iO2eQ2:p-0Q5W!zM'jO3g02V3S8t!zn0O!sG-S8uO4Q!sl&uO2!$0V,101eQ8keQ7QQ!z~$!z|,!$'1$k!#j^$!{-'!s8%!#tO&!#>5i!{%U!tb$!{%KS8v!x8$L!z{/!uL%!#<P0w!#<P$mp+03g!#<P0!#<c$!x58oO2S8x!vE0Q8x!vC,O2e!wB'l!x07mO3S8yQ!x-;!sE$z!x-,z!x-6ne!#>>%g02W8S8{!sq/!#:Q$!st$O2S8|Q8jQ2mQ8|Q8mQ1tQ8|!#V\$}O3S8~O4S90eQ90g02XBS91p,2fxQ1^g02YOS92Q6]Q2mQ2:Q2;Q1tQ2:!se$93Q2mQ1>Q7eO1Q7DQ7e!v9%94!s?6!#p/&!yN$!sA%O1S95O3O3S96Q7gQ8`Q8~p+040!#8j\l!#8j4S97Q6K!#8k$Q2!&vD%3nQ2Zg02ZhS98Q6qQ64O1S99Q2m!t}$Q!%cy$!s4,!%d2$O1S9:!s<&7_!sE-dO1S9;!s7-eO1S9<!s7,5@O1S9=!s7-AO1S9>!s7-DO1S9?!s7'j!t5'`!s/3!$/o&!s`+6U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s4+7b!s=-`!sK0a!s40!vz06c!s40d!s40e!s40f!s40g!s40hO1Q1t!yp%3!s$ES9@!sE?Q1tg02\2S9AO1Q1aQ6nO1S9BQ!#B{$!#Cz'!#Ci'!#CX'!#CG'8^Q!#CP11b!#n-%7!&SL$9C!#o,$!sJ0!%k4%!sB8c!s=9d!s=9e!s=85@!s=9A!s=9D!s=9E!s=86R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9!y>96!y>96!y>96f!s=9g!s=9h!s=%!#K`-!s$YS9D!s3,!t5$gQ8i!s/'lQ1tQ8g!#9x$E!}^$!#;3%8gO2O1S9F!sH'Q!#Ny%!s%$7e!#O#$9G!$St$9HQ7eO2S9IQ5TQ!s4$!s/$GQ5JQ5T!sV%!#Io$O4Q1eO4S9J!$?b+Q2mQ!saBjQ5yO4Q5EO4Q6o!#z7$9I!u/%KO3O9S9LQ7OQ29Q5Qg02]9S9MQ1v!$'3$2S9N!s|$!s9+Q!sU$O4S9OO2Q1GQ9Ng02^CS9PQ1^Q!#=>%;Q93Q96g02_ES9QQ2X!#<I%!&US$97O2Q8~O5Q!$+D&8Q9OO3dQ2<g02`RS9RQ16f0O1Q16f1O1Q1!#~G$6f2O1f1f0!$/v'5Xf3f2O2!s/%1O2O3S9S!$Lj%!sI+!#i/$!s/$0O2!sc&6f3O1!sA$!$Lw%S9TQ9S!sB&4O1!t$$!sB&g02a0!$xq%3f0n20!#AD&12!s-%0i2?2b!#D'$?i2@2b!#sG$@i2A1n!s1$AS9UQ!uR49TpB112?!s+$@!s+$AS9Vf0Q1;Q2YQ1OQ2XO1S9W!$L~%2XO!$6:&5X!sK%!uT$Q1;Q9WO2O3dO4i2B1HpB212BS9X!,+u$!u4$L!$Ua-g02aTS9Y!#Ru$41!#Rubm!#RuB9Zg02bZS9[Q9LO1S9\!x;%jQ!+mH&Q!+mC$2c_S9]g02dhQ7gg0!#vm$9^Q9\O2O2Q2rO3S9!$Sw$!$R8+4!&bi5!u]%g5S9`!#Ew%oQ9ZQ9LO4!$XX34!&f/%3!&f/3!$,{$!u5$h:S9a!u5&bO2O1g02i=S9cQ9Z!sb$g02jES9d!sJ&eO!&a-&O!$Sg/!$Z2/!wJ+2!wJcn!wJDfQ!w=0!vd54!vd8Q!v_'40Q9f!v_:2!v_%40!v_:fQ!vR%Q9cQ9f!ss&!v@9!$]J?4!%Wf%4!%Wf365!s=,!$ZBC!%WZ,9!&Oz+41O!$ZB+!s3%ZO2S9!&Oz89gQ1UQ9h!sb,O!$h~54!%WZJ4!%WZJ!yO24!yOb40!yODi!yOC6!yOB2Q9i!yO:4!x>&2!yO:i!yO/i!ss&!yO3!v/05!v/c1!v/DjQ9\f1!v/51H!#:+$S9k!v8&7!s5%l!v;>3Q9j!v;:!&mz%4!ud%S9m!v>+1!v>'j!v>/j!sv&!v>1!|_A!%Z{%4!%ZX$S9n!|b4!%ZrH4!%Zr,9!$wi+4!%Zr-4!%Zr'9!$wi89o!|b$p!sb,!|b8!%ZrJ4!%Zr=S9q!|e0!yV+7!yVc3!yVBQ9\f3!yS8!|V$S9r!u4&:!s5%s!yS>6!u'&8!u'c4!{[Dt!zc:8!yW&6!yW&u!yW+4!zc't!zc/t!sS%!zc3!v+5!|J&v!v+&;!s5%w!v+>7!v+&9!v+c5!v+Dx!v+:9!v+&7!v+&y!v++5!v+'x!v+/!}:&!v+0!}gA!%_6%4!%^k$S9z!}g4!%_,H4!%_,,9{!}g,!%_,-4!%_,'9|!}g9{!}g$|!sb,!}g8!%_,J4=!xS%}!}j;~!}j0!yG2!~L$S:0Q!sf3!y;0:!y;&<!y;c8!y;C:1!y;:<!x1&:!x1%:2!x1+8!y;&:1!y;-:1!sS%!y;1!uJ/;!uJ&=!uJc9!uJD3!uJ:!&oY%4!&o6$S:4!uJ+9!uJ'3!uJ/3!sS%!uJ-!{]A!%`F%4!%_{$S:!#D&4!%`=H4!%`=,:6!{],!%`=-4!%`=':7!{]8:6Q1UQ:7!sb,!{]8!%`=J4A!zx%8!{]::9!#:I0!xe'=!xe&?!xec;!#:QC!xb8@!wZ&>!wZ&:!wZ+<Q!$Vr,4@!tnc<!zUD;!yr/;!tc%!yr0!u23!&so%4!&sL$S:<!u2+=Q1O!#k[$:=!sH,O3S:>f0!wM$7!su&!s[3!ug+A!ugc=!ugD?Q99!ug+?!tv%1tQ9AO1!ul>B!ul&@!sH$!u4+>Q!ua%!s=%!zD'ef0O1Q:>Q9UQ!#W@&65Q:=!#W8%64!#W8165!#W8':=!#W8%!#W3$!#7K&I!sM$4Q1MQ1N!s2%O2dO3Q:=O3Q6@Q1<Q:=!|&$!u13!+2[%4!+2;$S:@!u4+@f0!s?,O3i2C1b!wn$Cf1Q65f0O6!su5!%ep%4!%eM$S:A!su+?!#3V%!%eg&g02kIS:B!#4K=!&vz%4!&vW$S:C!#4K3!&vqH4!&vq,:D!#4K+!&vq-4!&vq':E!#4K8DQ1UQ:E!sb,!#4K7!&vqJ4!&vqEf@Q7Q!{{'!w_-!us&!+76-!,Ma:@O5S:FQ1!$dX+f@!$dU$:G!$dU$:H!vO6?!vO-I!vO,B!vO/B!vO+J!v$+1HfBQ2bO2S:KQ2fO3S:L!uX%S:M!s/'N!vm$I!vm$J!t$,!sk2iO2S:O!vw,!+8=/S:P!s/'Q!v}01Hf!$}_$:R!w-&!+8L5S:SO2S:TO2S:UO2S:VO2f0Q7QQ:FQ:Vg02kcS:Wp!%Pv94Df@Q!,MI+oO3S:Xp+04=f8Q2<O:!sp$HQ:U!}1&!tW%D!w>$!s6$GQ1<f0!wF$!|`%S:!{O$<Q:Gf8Q2]Q29!#`L$Q2]Q:X!y,&6!t#$NQ:TQ:Ig02m3S:ZQ:Mf0fMO1O2i2D2Hc!sx$D!sQ$QQ:SQ:IQ:ZQ:P!sL'!sF&!vT$f:f1g02mRS:[f1Q:XQ2qQ2<f0O5O2i2E2Hr!sU$E!s+$5!$?F+O4i2F3HmspB212F!#4=$i2G4__rc!s4$G!sY$Fi2H4Hinv!s4$H!%`d$n211100001012!s/$0!#8P$Bi2I3Hf!tB%I!sSEJ2H!,O{$J!sRC!|_&!sL&0!sL-127000i2K1e!u-$Ki2L4Hsok!s4$Li2M3Hfb!s3$Mi2N3Hv!s3%Ni2O5Hpin!uy%Oi2P4Hsc!$-5$Pi2Q4Hsc!$-I$Qi2R3Ch!v6%Ri2S2E!s?%Si2T2H!tq%Tf0O1Q2_Q6?O1!$yN%!%7d$2_Q6BO!#iw$:!}]&6A!}V$S:\!x/$n^S:]!%;0-iO2!~2-i!sS&^O1S:!#`B0!&Q1%2JQ1ig02o?S:`!sA/!,cI,!s:1!|a'Q1r!sB2Q2>Q!$03+!s`'f!sD&S:aO2Q1SQ:a!sp&!sn%g02o\S:b!sU2Q1S!u6&2S:c!s~$!s7%!s~'g!s~+dO2Q1UQ:d!sT$!s~,30CS:e!sU2Q:^!u~&!uf+h!tA+T!uS'g030iS:f!sH3!sc+!tU+i!sc+!s5'!v?+!t/+!sJ,!s_-j!s;/!$6J'!s%$2mQ1ug031OS:gg032;S:hQ1Bg032dS:i!s1%3M!s-&n!,f9$2S:jg034LS:kQ1BQ5@O2S:lO3S:mQ!sf$Q!sa$Q:jQ!sH%1eO2S:nO3S:o!s9'!$/E%2S:pO3O3Q:g!sb'!s{%AO2S:q!s:'lQ!sM%g0355!s;'p!sr'bO2S:r!sD%aO2S:s!yk$!uU$!t#-!tl+oQ:r!tC2!t8/!s{%dO2!sJ%!ss%!$9t%!s9$!%7B'36MS:t!s^$!s+$!%$T%f3Q!s</!s+%!%7j$3O2S:uf3!sQ'O4!s2;O4f1!sa02O2S:v!sI1!$;HC!s=8g036kS:w!$;Y8!$;p?5!%+[/O6S:x!$QiK6}!$<R$g037OS:y!sw'!%:D$_O2O3!s3'4O2S:z!$<m-!%6u^:z!%-a0!srB!v7W!uU%!t1+S:{O6S:|!t9C!$giUg038!,rC$!$l,,1lO1O3S:}!$g~2!$VEE:}!u'+!$hS-:{O8!s$%!$pOBU4__x!s4%Ui2V4__x!#?]$VQ!#3q':^g038US;!#F2%S;!%K7%f!#8m+f3O2f!#8H/!sG$!#6-$S;2Q;2Q!sf,3!#8R&of3O2Q1Sf3!,{S'!s^$4!s^&4!#GR-!s+2!$H+&U!s+$Vf0f3f!#6a&mO1f8f9f:!#9r$7!uk$!$C2&B2125i2W1q!s1$Wi2X2H!#ML$Xi2Y2H!sO%Yi2Z2H!$Cm$Zi2[2H!vZ%[!s+$!#<c&DQ2_Q:\O1ep!%LW-2_Q6DO1Q:]Q3`Q1f!$GC%X!u]$!#7z%!s0$\!#<{/\!un&5O!%O:&!sd/Y!sd2S;6!wG'\Q:`Q;6!$E$%Q1f!s3,!#<{-!s;&!$^_$!$P{$;7!#=#/!t>/Z!t>48!sZ&9!sj%;9!%>c/Q:bQ!sI&!t0$!uD$2!#=-&\!t,3[!t,4:!t,&;O2Q1UQ;;!#=D/Q:eQ!sI&Q;5!#=8+!sz/\!sz4<!t^&!#=N'Q:fQ!s<'!sm+!ti2]!sm4=!sW&=!#=Q-!s<'!sg5^!xW81BQ:]!sH&_!sH-!#BV+!sA$`!tB&>!|m+!t;$>!sS$O!xL%!s3'!xL0!s;%!#BB3!s{$a!s{&!-#a$S;@O!x1%@!so&!x1-!sI%Q!#B12!sm$b!sm&A!sm&B!wq&B!wq5!sI%!#B'0!sj$c!sj&C!v>&!wa1C!s]2!tI+d!s]&D!sG%;D!wQ0!s<&!sW/e!wK/B!s%3!#?I>!#@3'!#AC'r!#[['!#?_8!s/%n!#@z%!#?b5!$RZ'!#??44O2f2!#?0,!#>z05O2!#>wfQ!#>+J!$SR%!#=c$!-75%2S;EQ:}O3!#>G'Q!#>B':z!#>:+1!sU+F!#>?M!#=bm76!#@s1!$y-I>Q1BQ;F!uZ876!uU'7!#@v$|!uRN!u;W;E!u;;!#?ql!$Y/%;E!#?TG;EQ22Q25O!$sx3:|!#?QH!#?I$!#?A$i2\4__x4!s4$\i2]4__x!%`h$]Q!}\2!#?R&Q1Vf!#6I&!#?Z&!|$$!#5Y,;5!#?J'!#<+'f4!s[0\!s[$!#@743Q1TO3!se-!%2a&4O2Q1Sf4!#6z&;4!sK+!s+>!#@&1!s+$\!s+$]f0f2f9f!%hn$f8f7f>f?p+03hO9!#@5$i2^2r!va%^i2_2q!s2%_i2`2H8!s2$`i2a2H!#@e$ai2b2H6!s2$bi2c2H5!s2$!#VQ$X!s+$!s8%W!s+$Y!s+$Z!s+$!#@Z$T!s+$B!#?n,fg0392S;GQ1hp+03!$``+!#a/$;HeQ;Hg03:;!%jK,6<O2g03:]S;IQ6=Q6>Q!%m_'!sF'O3!s:,!,L''!s3+!%ms$2:Q;!#b8+3!&ws-3!&ws';J!#9p%J!sM,!#}_A3!&qt%3!&qt4!%pM%68Q!%ml2!sV,!$:BC!&r%,;K!u6,!&r%-3!&r%';L!#gq7;K!uK$L!sb,O!%|B6!&r%J4!&r%H!&t#+!u;%!t|'j!t|+MO2!%QR&!%Os&l!$s1l!s1+]!sK'!tM$k!sL'!tj&kO!$885O!#qb5;NO3S;OQ!%gm6Q6QQ9BO1S;PO4S;Q!sH'sQ2rQ6tg03;AQ1[g03<JQ1hQ;PO2O2S;R!%gs,;S!s~-jQ5s!%iW+!t%%TO1S;UO4S;V!sP0!%zd$!sP%!sK%WO1S;XO4S;Y!tX/g03=SS;ZQ;Xg03>EQ;U!tN$Z!#<M$[O4S;\Q!%St+;]O3S;^O3S;_O3S;`O3S;a!%\K+l!%iR+j!s'$f;!%iR+j!w%$G!s4&k!%\S36~Q!%gX&l!%gX&!s+$!%gI&jQ71O2Q!%g+$j!%g++7<Q!%ac&lp+03ep+03fO!$od0!%YdCmQ!%Yd%B!$xdl!s1+^!z00l!z02l!z0Lb!$qh$;c!%a}-!%[X8;b!$ir$;d!%[V9lQ;!%ac%S;!%[Y&;OQ;QQ;`!xA/!#Fe$j!%uE&p!&-K&!s'$b!xN,]!xN0^!xN?_!xN8]Q!%`W%!s3'!$r9_!%IY:!%/_G!#?j&S;fO7S;g!#?p';g!#?jB!t}$jQ82Q1S!%zc%S;hO2!s;$4!%0#$!#L{-!#=_$!v6&p+03`O2!zxY;d!%a^D;b!#3q$!y%>;Q!y%$i!y%-SQ;_f4!#:$+7B!sO$RO2!s1&!%bZ-1!sw4S!sw$j!sw-VQ;^!#3=/!&4Z,kO1!s0,f=!%hp&!sB,!%hw'!|['!z%;!#;T+!z-4!sv-!#3[%!s80!z8y!#^}/7;!$y&C;k!yc3nO2S;l!yc2\!yc3S;m!us/p+03b!yk\cQ5s!#3qD;U!ykBV!xr$n!xr-YQ;]!xr/!&53-!xV$!s0'f!&+P'q!xr5q!xrDq!xr=q!xr4q!xr4;kQ!vm%q!vm-a!vm^60!vmFX!vmBY!vm$o!vm-!#=>'f0Q1S!}Y'XO2S;p!s4'[O2S;q!su6\O4eQ!%l5$;OO2S;r!%l8$!s$%!%jv+!sT$!%kM';aO3O4S;seQ;sQ!%l41mQ;bO3S;t!sV&;\!s/'!#?i&!#@D'!#@w';QQ!%l?$O3O3S;uO3S;v!%lH0m!v=$vO4S;weQ;wQ!%lC040!%lC$;x!%lC<40!%lC$;y!%lC$;z!sG6jO2S;{!$,x$;|!sG6lO2S;}!%lC2;~!sQ52]O2S<!$&L$S<1!%]o$<2O2S<3O2S<4O2fIQ7QQ;zQ<4!%lN$;|Q<3!%lN$;~Q<2!$0X$!sc$p!%k3$!%lC7!um$!$9f+0!#@Qbl!s1,_!#@Q/m!#@Q1m!#@QJ<5!%lt5;y!u,&<5Q!%ll4;{!sD-!%ld$<6!sG0}!sG-!%l\3<0Q!sU%!%AM-<7eQ<7eQ7dQ<5!vI%7gO3S<8eS<9Q<8Q7QQ!%gj$!%gI$!%g-$!%fj4mO2S<:!%fj%mQ7wO2S<;O2S<<!sQ3`O2S<=!sQ&`Q1JQ7jO1S<>O2S<?O2S<@!sY/!#NC,2S<!,w2$!s8'!sc$iO1S<BO2S<CO2S<D!sc1q!sc-E!#N8+nO1Q!s[%FO2S<G!zL&HO2S<IO2S<JO2S<KO2S<LO2S<M!%eL3!%Q?+!%;g'!%Z+7Q8:Q!%^q1!%Vn8qQ<MQ!%^q0Q8AQ!%[92f!t39DQ8Ef0Q!%W|,f!t48sQ<LQ!%W|GH!t79GQ!%Tm5H!t:8uQ<KQ!%TmHN!t;9IQ!%Q|6N!t<7<<Q<J!s/$:Q<;!sg'KQ!%PR&op!%nQ$!t57NQ!%NQ&!sL$h!#:u1!t-%@Q<I!s/$=Q<?!uD2!{3%bQ1i!&U/$bp+03c!uJ7!%W9u;fO!%R-U<>!%R-K!s+$>!%W'-!#I@$Sf1!sm$!#_q3>!%_S$!~N%b!v1=!vx&DQ<H!s/$AQ<C!vx4!~M%40O!-v[$!s5,p+03e!w&~!w&/:~!w&XB!w&RS<N!w,0l!w,+!%g68<O!w0'!v5,!vAB!w:&GQ!%DO$<EQ<F!w:6q!w:1q!sw-d!}b8<NQ!t\/q!t\-!sc>!%X=1O!%XC3Q!%X>&!$|vf!s1+`!#=\/n!#=\1n!#=\KP!%Xo$<Q!wn$Q<Q!%WL9<P!%Xo$<!%Y@%<R!sO>lO2S<!%Y@%<S!%Xo9<P!%Xo$<!%Y@%<T!sx>nO2S<!%Y@%<U!%Xo'!sO49BO2S<!%Y@%<V!#3&$!sO7;TO2S<W!sO&W!{O%!sO8WO2S<X!sO&X!sO+!#?k,!#?q&YeQ<YeQ8XQ<PQ!%43$!%<{X9BQ<>O4S<!%Z]3;TQ<BO4S<!%Z]3;W!s@&\!%5?5S<]O2S<^eS<_Q<^Q8bQ!%Yr&!%$$f!s1+a!zT0o!zT2o!zTJ!%ZK$<`eS<aQ<`Q7Q!%XO'41!u+&3!u+co!s1,b!u+/40!u+1!#3I$!|ZHbQ!%Z8/jQ60!%Zp$<c!%Z8$<dO4S<eQ!%Zp,41Q<bQ8mO4S<f!%ZQ161O2Q!%Z=~!%Z=D60O!%Z=g!sn$!%Z=B!#7=88pQ!%Ww1!#7$5!#GT'VQ7BQ<!#e5%<g!tG&!sD$VQ<g!%Ww/Q8sQ<bQ<c!%Rh5<dO3!%Re'!wk%!%Re'<dO3S<h!%Re$<bQ<h!%Re4<eeQ7QQ!xB$Q!%Wm1o!%Wm3o!%Wm38vQ!%UY%41p+03kO!%UY3h!uo9oO2S<i!%UY0<i!%UY3<b!%UY/!%UK,!zQ&z!uV+!%U=6<f!%U=&Q!%U8&!s^%2mQ8|Q<dQ8}O3S<jO4S<keS<lQ<kQ!%Tp+Q!%Tk/r!s/,!%Tt'O3S<!#;7$!%T]%!%Tk6;P!$I5%!s<1U!s<8XO2Q!%U,$!t+%nQ7gQ<]Q<jp!%-$$!#3RY!%Ul'+03c!#3R/1!#3R11!#3R<S<o!%Ub442Q2ZQ!%U]%7O1S<pQ!%Pe'!%U]-qQ2!%QE+!%UU'!%UM'!%UE'!%U='!%U5'!%U,F;U!s/'X!s/'[Q!%Q[<S<q!s,%!x<$!%Q\&;WO1S<sQ!#;_U!#;N'!#;='<\Q!%HZ-!tF't!sE$gQ<cQ9EO3S<uQ!%HC0!%G?C60!%G?&;XO!%GrIs!sY+U!sY59JQ;PO4Q9K!ts'vO9S<wQ;vQ29Q!%Gq3!s@$O4S<xO!%Gq%Q!%Gl1<mQ<nQ!%Gg'<]!%Gg%<oO2Q<jO5S<y!#x:'8Q<x!%Gj$Q!%Cv<!%5so!{q+dQ!{q/2!{q22!#<EKzQ9[Q<wO1S<{!%DE7Q9]Q9^Q<{O2O!%D1%<|!#[{%2tQ9lO3S<}!$$c-Q!%6_0<zQ<wO!$uW&!%6E,!%9]&<zQ9a!tR&~!$qL&<z!sd%9d!s@%=0!%CXO6!w1c2!w1,e!w103!w123!w1K=1Q!w%0!vd/!#d3$8!$+O$S=2!vm<4Q=1!vm/!$pU,6!#5+%4!$pU$=3!w/4=1Q!w#,=1!sv&0!%D7J!%:<08p!%:<-!%7v1!wT2!%5we!wT+g!wT05!wT25!wTL4!wT=9sO3S=5!wK<6Q=4!{:0u!w154!w1/4!s\&0!%Aq>!%66e!vC+h!vC06!vC26!vCL6Q<{!%BJ,!vC+9kQ9wO3S=7!vC<7Q=6!vC0!%73+!%Av&=6!vC/6!s\&0!%AvB!%6s0!zF$!%6s'!%4R1!v{+;!v{c7!v{,j!v{08!v{28!v{L8Q<{!%?r,!v{,!%?i&>!~n'9!w+<!%6Nm!uV+k!uV09!uV29!uVL:!xm/!%6e,!%@$&=:!xm/:!uE%!xm3!v:3!%?w&!+{E%S=;!v:<!%7>m!v:+l!v:0:!v:2:!v:L<!v:0!%7U+!%@6&=<!v:/<!uE%!v:0!|#6!%7=0!|#$!%7='!%4t1!vr/:0Q:8O3S==!vi<>!%3Rl!vi+o!vi0=!vi2=!viL>!vi0!%5\+!%=d&=>!vi/>!uE%!vi1!ua/?!%3Ll!s1+0!ua0>!ua2>!uaL?!ua0!%5V+!%={&=?!ua/!%4F%!ua-!yJ7A!yJ4!'orH4!'or,=!,FT+4!'or-4!'or'=!,FT8=@Q1UQ=A!sb,O!%0<6B!$GIJ!'or=S=B!#8i0!x_'A!x_&C!x_c?!s1,2!x_0@!x_2@!x_LC!x_0!%2:+!%=x0D!u0c@!s1,3!u00A!u02A!u0LD!zH/D!x3$!zH1!uI%!%7R+!%>7$7O1S=Ep!%7Z,S=F!%>72!s[2!u~+E!u~cA!s1,4!u~0B!u~2B!u~LGQ<p!u~+G!uO%!%>h'S=H!v-1!#IE,F!#IE%D!#IE%I!uk+>Q!v@%!s@%!{T'!%>n$=F!%>n/8Q=E!%>n&7O!%>n18!%>n'=EO!%>n<7Q1!%>n'7!%>n$=EO!%>n&=EQ!%>n6!-CF%4!-B{$S=J!u4+!%>n%!-C<&!xH$CS=Kf1Q68!%>l8!'wR%4!'w/$S=L!ss+?!#4a%!'wI'!%>g?!,31%4!,2f$S=M!#5Q3!,3$H4!,3$,=N!#5Q+!,3$-4!,3$'=O!#5Q8NQ1UQ=O!sb,!#5Q7HO1O1S=P!#5TF!,3'=S=Q!#5T&!%>m-!w^/!uy&!-Gu-!%>Q$!%>97!-Gu,=R!uy,!-Gu-4!-Gu'=SO2S=TQ!%=|&!s+%S=U!v#$R!v#$!sh-O2S=V!#@'&!%=r,G!v&%WO3S=X!sp1Y!v00!%=l'!-H/5S=!t`$[O2S=\O2S=]O2S=^!%=o'=]Q!%=j=Hf@Q2!#5a$!%=\0=\!%=\/H!$:-$=_Q!%=I$@!%=I72!,yh&6Q7QQ=UQ=[Q=RQ=Tg03?NS=`!uC$K!#5;/J!#5;bF!s1,9!#5;/G!#5;1G!#5;Kag03?lS=bQ<rQ2b!uI$1Q1OQ2eO1S=cf>Q!+e1$9Q1<Q=c!uh$!wq&KQ=c!#3T+cQ!%A/,2f!~~'!#5'-=cQ2f!%},&e!#5'1=c!#5''2f!#5'1HfC!tk$f0O6i2d1A!s?$di2e3_!%<L%ei2f2_H!s2$f!wZ$YQ=Z!wZ$VQ:ZQ=Xg03A1S=d!,Xc1!zZ%O2S=!uh$f!#mO%3nQ=e!s>%gQ=dQ3tO1S=h!sD'uO2S=ig03AVS=jQ!$ez&4;O2S=k!$|0$=l!sT&=k!#n0%!$~+%=m!s4'f!s`,=O!'=C6S=ng03BGS=oQ1ZQ4FO2S=pQ!$~y%!{v$q!ss&4FO!$~0$TQ4G!sl3r!t@'!sY$sQ1sg03BoS=t!s}%!&'^$0000i2g2Ha!vf$gS=uQ!sS$!t1'!s~/!sF$vQ!tg%1hO2S=wQ!t\+1hO2Q2>!tT1x!st&!tD%1h!tD,!t>'y!t>01iO2S=z!tA1{Q=j!#4y%LO!%>Y%=|!sX'!s>'O2Q=z!w,,!s>%NO!$VZ3!tf$}!u<'[O2S=~!u<-[O2Q;7!sT0>0!u<1[!u<4>1!sH'm!u10>2!t6'mO2S>3!t6-m!x&+1n!tl2>4!t>1m!t>55!vT1n!wl2>6p-0!#{o&!s%%!#{u1!%<29vO4!%<9'!s='1Q:uO4O4S>7!#|QB!${$K2AO2Q24O3S>8Q7!%:0'kO2S>9!$\Y&>:!%9z_>9Q22Q>!&{a'>;!$y+wF!$y+~!$y+0F!t3&Q!'&n95O!%<Z/!sK96O6O8O8S><!$y5P!s+$>i2h4__p!sF%h!y|4!&YK&ZO2S>=!'K[&3!$y=%!s<$>O2Q!%9A+Tf3O2f6O2f8!{j1?!s5/!$%`,!$x&->!s+$hf0Q;!$BW%4F!%,N%qp+04TO!$^w%4TO1!sD$f=fYf^!#8S$9S>@!$#1$i2i7__sat5!$x&$ii2j!s7&!$xG$ji2k!s7&!$x|$ki2l!s7%6!vU%li2m!s7&!v`%mi2n!s7&!$$?$ni2o!s7&!$$J$oi2p!s7&!#;>$pi2q!s7&!$y0$qi2r!s7&!$y_$ri2s5cst!$zF%si2t4cstr!s4$t!#Dd%D!#;Y%!%Ue'Q:[f1Q2q!%U`0u3Hr!#3V$u!s+$!%Ua/!sw$!%UZ%!s+$!%UR%!s+$H!%TIGI!sLH!%U=c!tl$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!sp$E!&>Y$UQ;M!y;%3jO1!$vc'!$tj-!$tQ'!$Z'+!$Z='!$s:-;Q;ZQ;XQ;[O4S>A!#yg'3S>BO3S>CO3S>DO3S>EO3S>FQ!$mr1>EQ!$h%1>DQ!$gB1>CQ!$a`1>BQ!$^'-!tF,!$BV$;qQ;p!$]m4>AO4eQ!$]bH>FO3O4S>GeQ>G!$]b%!$]R'>AQ;uO3S>H!$\{5>HO4S>IeQ>IQ!$V9$!$;s$!$9{$!$/#B93O3S>JQ!$,l3!$+FC9O1S>KQ!$+F69:Q!$&j%>L!#U&&Q<sQ<tQ!$%Q0<vO9S>MQ>H!$#{7!s@$O4S>N!$#{:!u0%!$#_/>N!$#_G!#}v$>MO1S>O!#}v>>OO!#}v'>PQ!#}hB>M!#}hD!tD%Q!#}h5!s@%R!#}hI=1Q!u20>PQ!#{hB!tm-!#{N8!te,!#{N&!t]:!#{NC:p!#{NF=4!u:5!#yWA!w%/!#yW7!u:-!#yW%!u:4!tL'6Q>O!#wn,>PQ!#w`B!tL/!#w`7!tL-!#w`%!tL2!#w`C!vX$!#w`==8Q>O!#uw,>PQ!#u`?=:!u+/!#sw8!u+-!#sw%!u+3!t:,!#s`>=<!t:0!#qw7!t:-!#qw%!t:0!#qwC!to$!#qw=>PQ!#qi?=>!tr0!#p$7!tr-!#p$%!tr1!#p$0=?!sx0!#n?7!sx-!#n?%!sx-!#n?C!uj$!#n?'!#ky<=C!tX0!#j84=D!tX/!#hO%!tX0!s`%!#hO29O1S>Sp!#hO->T!#hOD=GQ>K!t=$!#fQ2!#f7/!t$%!#f76>T!#f7/:Q>S!#f7&9!#f72:!#X2'>S!#f7=9!#f7,9!#f7$>S!#Ya'>SQ!#eK$:!#eK,!#e10!wS$!#e1=!#do0!sT$!#do'!#bNF!sX$!#bN'!#_jP!#n]$!#_j9!#_]Bp!#_]9Q:ZQ:LQ=fQ=gQ=hQ=iQ=lQ=nQ=pQ=rQ=uQ=vQ=wQ=xQ=yQ={Q=|Q=}Q=~Q>0Q>1Q>2Q>3Q>4Q>5Q!#S5D!#RYD!#PlD!#R,,!#N:X!s+$!#N24Sf2Q>!-B7%>>f3O2Q!#MTNQ!#Lt&!s+$i!s+$j!s+$!%v-$l!s+$m!s+$n!s+$o!s+$!'yd$!%_s$!#KG$!%v5$!#KM2!#`$1!#dW%O!}C'aQ=bQ>LQ2!%Xf$1Q=Wf>Q!,9Q$!#ba$W!xl$=X!yG'P!#bV-!#h?'I!#yn&012C!sa'PO2!#b&%i!#b&$!tp$d!sK$e!tn&!#M=2p!#M=-!sJ$!#M6~!#M6~!#M6[n200212C!sq%2!sz$!s'$i2v2b!sy%v!s+$Ci2w4Hsz!s:%w!s+$S!so$T!so$1!sn$125!sn%12K1112!#fL$C!s+$!+l&A!-]%%3!-]%83`p!$mm+!-]%H3!-]%,>U!#ot'3!-]%-3!-]%'>V!#ro7>U!|{$V!sb,!#ro63!-]%J3!-]%Gei2x3C2!z:%xi2y3C5!{7%y!s+%i2z3C4!wQ%zi2{3P2!y;%{i2|2P!+_R$|!yA+0!yg9i2}2P!tC%}!ym7!sR1~2P8!s2$~!sR?212Bi303FRIpB2130i313Pzf!s3$1i323Pza!s3$2i333Pin!s3$3i345Pstrm!s5$4i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H!uu$39i3:3HGR!s3$:i3;3_H!u7$3;!ucD3<3_H7!sS$<!sSE=3_H6!sS$=!sSE>3_H5!sS$>!sSC!x-D3?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H!y1$3A!sSEB3_H1!sS$B!uJC!s+$e!sLHf!y~EC3Hfl!xi$Ci3D3HIN!tT$Di3E4HOUT!s4$E!u7EF5H!z:%013F!x2EG3HP!tr$3G!sSEH3HHD!sS$H!sSEI3HPV!sS$I!sSEJ2HW!sR$J!sREK2HS!sR$K!sREL3Hsp!sS$L!sS=i3M2RF!wB$Mi3N2Ch!s2$Ni3O2Cp!s2$Oi3P2Cw!s2$Pi3Q3Hol!s}$Qi3R3Hao!s3$R!weES4Eout!sT$S!sTET3Ein!sS$T!ubEU2Lh!sR$U!sREV2L!v5%V!sREW2Lw!sR$W!{+EX2HC!sR$X!s+$@i3Y2MF!s2$Y!|8G!}Y-!sL?!}RDi3Z3HR!tY%Z!sSC!wNC!s+$e!sLHf!xBE[2Zs!tf$[!sxG3N!v/HO!sLHP!x/C!v{%i3\2MP!s2$\!w/E]2M!}E%]!tRG!#6/Di3^3Hpb!sy$^!syHf!syE_3Har!sy$_!sSE`3Hsc!sS$`!sS'1!{X<a4El!+<4$3ai3b3Eh!s3%b!xxEc3Ew!sS%c!sS=i3d3HS!#;3$di3e3HRZ!s3$!zODi3f2H!xA%!v@+10!u>;g5E!+SR$213g!s;$:i3h5R!s;+hi3i3Hsz!sw$ii3j2H!#3I$ji3k3Rh!vP%k!tJ$Ri3l2G!#<6$li3m2G!tb$3mi3n2EG!s2$ni3o3P1!s?%oi3p3HR!s@%pi3q3HDI!s3$qi3r1!#5-$ri3s1!sI%si3t1!#3j$ti3u1!#;6$ui3v2m!tE%vi3w4reg!w#%wo").
Qed.

(* ===== +0xca8 (flush_pending returned): pending left -> the early return, else the crc bytes at +0xcb8 ===== *)

Definition hc2p_pc (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrP.f_deflate + 0xc58)) : word) else ((waddr! (AddrP.f_deflate + 0xd98)) : word).

Lemma hc2p_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc48)) : word) m s6p_rom) (mkst R (hc2p_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ (ds_pending X = 0 -> getr R 11 = zw 0 /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  unfold hc2p_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; split; reg1 HR Hfr | fr_weak Hfr].
  - runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

(* ===== +0xcb8: the two crc bytes, crc32(0, NULL, 0) walked through, adler := 0, on to +0xd04 ===== *)

Local Ltac hcsc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte; lia
        | rewrite land255_mod; reflexivity
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Lemma hc3p_blk : forall regs m1 m Y,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_pending Y) -> getr regs 10 = zw strm ->
  0 <= ds_pending Y -> ds_pending Y + 2 <= PBL -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc58)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xca4)) : word) M s6p_rom)
    /\ DI m1 M (hc_cr Y) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y HDI HRG P11 P10 Hp0 Hp2 Had.
  open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 37%nat)] 60%nat
    [true] [RVal (EVar 36); RVal (EVar 38)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64)] [PB; ds_pending Y; cs_adler (ds_strm Y)].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  ex2. split; [exact Hms|].
  split.
  { unfold hc_cr. cbv zeta.
    eapply DI_st_adler; [| reflexivity | unfold crc32_init; lia].
    eapply DI_put_byte; [| hcsc | hcsc | hcsc | hcsc | hcsc].
    eapply DI_put_byte; [exact HDI | hcsc | hcsc | hcsc | hcsc | hcsc]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ===== +0xd04: status := BUSY_STATE, flush_pending(strm) (ra := +0xd14) ===== *)

Lemma hc5p_blk : forall regs m1 m Z0,
  DI m1 m Z0 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xca4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (set_status Z0 BUSY_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xcb4)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Z0 HDI HRG. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_status C8.
  runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
    (@nil bool) NoReads NoBounds (@nil Z).
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  ex2. split; [exact Hms|]. split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ===== +0xd14 (flush_pending returned): pending left -> the early return, else the block test (a0 = strm, a1 = flush) ===== *)

Definition hc6p_pc (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrP.f_deflate + 0xcc4)) : word) else ((waddr! (AddrP.f_deflate + 0xd98)) : word).

Lemma hc6p_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcb4)) : word) m s6p_rom) (mkst R (hc6p_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  unfold hc6p_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ===== HCRC_STATE, the body +0xc88 to the block test +0xd24 or the early return +0xdf8 ===== *)

(* the model's HCRC_STATE as the walk runs it: (the state at the stop, returned with pending output?). It is        's
   D6U/Defl6x_2.gzx_hcrc (Defl6x_Tp.gzx_hcrc_hcf), whose gzx_hcrc_eq ties it to DeflateGz.deflate_hcrc_state *)
Definition hcf (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  if hc_room h X && negb (ds_pending (flush_pending X) =? 0) then (flush_pending X, true)
  else (hc_f h X, negb (ds_pending (hc_f h X) =? 0)).

Definition hc_pc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else pc0.

Lemma hcrc_blkp : forall regs m1 m X G h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> 0 < G ->
  G + 72 <= 2 ^ 64 -> cell DPImg.psegs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_buf_size X < 2 ^ 31 ->
  (hc_room h X = true -> Defl6_M_free.fp_pre6 PBL X /\ 0 <= ds_pending (flush_pending X) < 2 ^ 63) ->
  (gzh_hcrc h <> 0 -> (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
     0 <= ds_pending (hc_x1 h X) /\ ds_pending (hc_x1 h X) + 2 <= PBL /\ 0 <= cs_adler (ds_strm (hc_x1 h X)) < 2 ^ 64) ->
  ((hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
     Defl6_M_free.fp_pre6 PBL (set_status (hc_y h X) BUSY_STATE) /\ 0 <= ds_pending (hc_f h X) < 2 ^ 63) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom)
                       (mkst R (hc_pc (snd (hcf h X)) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)) M s6p_rom)
    /\ DI m1 M (fst (hcf h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R
    /\ (snd (hcf h X) = false -> getr R 10 = zw strm /\ getr R 11 = zw flush)
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G h HDI HRG P10 EG G0 G1 Chc Rhc Hp Hsz Hfp1 Hcr Hfp2.
  destruct (hc1p_blk regs m1 m X G h HDI HRG P10 EG G0 G1 Chc Rhc Hp Hsz) as (R1 & Hms1 & HRG1 & A10 & Anr & Ar & Hfr1).
  unfold hc1p_pc in Hms1.
  (* the tail from +0xd04: status := BUSY_STATE, flush_pending, then the block test or the early return *)
  assert (TAIL : forall R M Z0,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xca4)) : word) M s6p_rom) ->
    DI m1 M Z0 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R -> Z0 = hc_y h X ->
    (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r) ->
    (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
    exists R' M',
      msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom)
                         (mkst R' (hc_pc (snd (hcf h X)) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)) M' s6p_rom)
      /\ DI m1 M' (fst (hcf h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R'
      /\ (snd (hcf h X) = false -> getr R' 10 = zw strm /\ getr R' 11 = zw flush)
      /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R' r = getr regs r)).
  { intros R M Z0 Hms HDIz HRGz EZ Hfrz Hnr.
    destruct (Hfp2 Hnr) as (Hfpz & Hpz).
    assert (E1 : hc_room h X && negb (ds_pending (flush_pending X) =? 0) = false).
    { destruct (hc_room h X) eqn:Er; [|reflexivity]. rewrite (Hnr eq_refl). reflexivity. }
    unfold hcf. rewrite E1. cbn [fst snd].
    destruct (hc5p_blk R m1 M Z0 HDIz HRGz) as (R5 & M5 & Hms5 & HDI5 & HRG5 & B10 & B1 & Hfr5).
    rewrite EZ in HDI5.
    destruct (call_fpn R5 m1 M5 (set_status (hc_y h X) BUSY_STATE) ((waddr! (AddrP.f_deflate + 0xcb4)) : word)
                HDI5 HRG5 B10 B1 ltac:(apply ret_ok_even; reflexivity) Hfpz) as (R6 & M6 & Hms6 & HDI6 & HRG6 & C1 & Hfr6).
    change (flush_pending (set_status (hc_y h X) BUSY_STATE)) with (hc_f h X) in HDI6.
    destruct (hc6p_blk R6 m1 M6 (hc_f h X) HDI6 HRG6 Hpz) as (R7 & Hms7 & HRG7 & G10 & G11 & Hfr7).
    unfold hc6p_pc in Hms7.
    exists R7, M6.
    split; [| split; [exact HDI6|]; split; [exact HRG7|]; split; [intros _; exact (conj G10 G11)|];
              intros r Hr; rewrite (Hfr7 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
                                   (Hfr6 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
                                   (Hfr5 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)); exact (Hfrz r Hr)].
    destruct (Z.eqb_spec (ds_pending (hc_f h X)) 0) as [Hq|Hq]; cbv iota beta delta [negb hc_pc];
      (eapply msteps_trans; [exact Hms|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6 | exact Hms7]). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - (* no header crc: on to +0xd04 at once *)
    assert (Er : hc_room h X = false) by (unfold hc_room; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity).
    apply (TAIL R1 m X Hms1 HDI HRG1 ltac:(unfold hc_y; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity)
             ltac:(intros r Hr; apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity)
             ltac:(intros Hc; rewrite Er in Hc; discriminate Hc)).
  - (* the two crc bytes from Y (X, or flush_pending X when there was no room), then +0xd04 *)
    assert (CRB : forall R M Y,
      msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xc58)) : word) M s6p_rom) ->
      DI m1 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R -> getr R 11 = zw (ds_pending Y) -> getr R 10 = zw strm -> Y = hc_x1 h X ->
      (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r) ->
      (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
      exists R' M',
        msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R' ((waddr! (AddrP.f_deflate + 0xca4)) : word) M' s6p_rom)
        /\ DI m1 M' (hc_y h X) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R'
        /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R' r = getr regs r)).
    { intros R M Y Hms HDIy HRGy P11 P10' EY Hfry Hnr.
      destruct (Hcr H0 Hnr) as (Hy0 & Hy2 & Hya). rewrite <- EY in Hy0, Hy2, Hya.
      destruct (hc3p_blk R m1 M Y HDIy HRGy P11 P10' Hy0 Hy2 Hya) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
      split; [replace (hc_y h X) with (hc_cr Y) by (unfold hc_y; rewrite (proj2 (Z.eqb_neq _ _) H0), EY; reflexivity); exact HDI3|].
      split; [exact HRG3|].
      intros r Hr; rewrite (Hfr3 r Hr); exact (Hfry r Hr). }
    destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Hr|Hr].
    + (* no room: flush_pending first *)
      assert (Er : hc_room h X = true)
        by (unfold hc_room; rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_lt _ _) Hr); reflexivity).
      destruct (Hfp1 Er) as (Hfpx & Hpx).
      pose proof (Anr H0 Hr) as B1.
      destruct (call_fpn R1 m1 m X ((waddr! (AddrP.f_deflate + 0xc48)) : word) HDI HRG1 A10 B1
                  ltac:(apply ret_ok_even; reflexivity) Hfpx) as (R2 & M2 & Hms2 & HDI2 & HRG2 & C1 & Hfr2).
      replace (ds_pending_buf_size X <? ds_pending X + 2) with true in Hms1 by (symmetry; apply Z.ltb_lt; exact Hr).
      try rewrite (proj2 (Z.eqb_neq _ _) H0) in Hms1. cbv iota in Hms1.
      destruct (hc2p_blk R2 m1 M2 (flush_pending X) HDI2 HRG2 Hpx) as (R3 & Hms3 & HRG3 & D0 & Hfr3).
      unfold hc2p_pc in Hms3.
      destruct (Z.eqb_spec (ds_pending (flush_pending X)) 0) as [Hq|Hq].
      * destruct (D0 Hq) as (D11 & D10).
        destruct (CRB R3 M2 (flush_pending X) ltac:(eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3])
                    HDI2 HRG3 ltac:(rewrite Hq; exact D11) D10 ltac:(unfold hc_x1; rewrite Er; reflexivity)
                    ltac:(intros r Hr'; rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)),
                                                (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity));
                          apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity)
                    ltac:(intros _; exact Hq))
          as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
        exact (TAIL R5 M5 (hc_y h X) Hms5 HDI5 HRG5 eq_refl Hfr5 (fun _ => Hq)).
      * (* pending output left: the early return with flush_pending X *)
        assert (E1 : hc_room h X && negb (ds_pending (flush_pending X) =? 0) = true)
          by (rewrite Er, (proj2 (Z.eqb_neq _ _) Hq); reflexivity).
        unfold hcf. rewrite E1. cbn [fst snd].
        exists R3, M2.
        split; [unfold hc_pc; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        split; [exact HDI2|]. split; [exact HRG3|]. split; [intros Hf; discriminate Hf|].
        intros r Hr'; rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)),
                              (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity));
          apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity.
    + (* room for the two bytes *)
      assert (Er : hc_room h X = false)
        by (unfold hc_room; rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_ge _ _) Hr); reflexivity).
      replace (ds_pending_buf_size X <? ds_pending X + 2) with false in Hms1 by (symmetry; apply Z.ltb_ge; exact Hr).
      try rewrite (proj2 (Z.eqb_neq _ _) H0) in Hms1. cbv iota in Hms1.
      destruct (CRB R1 m X Hms1 HDI HRG1 (Ar H0 Hr) A10 ltac:(unfold hc_x1; rewrite Er; reflexivity)
                  ltac:(intros r Hr'; apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity)
                  ltac:(intros Hc; rewrite Er in Hc; discriminate Hc))
        as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
      exact (TAIL R5 M5 (hc_y h X) Hms5 HDI5 HRG5 eq_refl Hfr5 ltac:(intros Hc; rewrite Er in Hc; discriminate Hc)).
Qed.

End Walk.
End FXG.
