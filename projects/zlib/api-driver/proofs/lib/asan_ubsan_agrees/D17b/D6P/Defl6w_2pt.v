(*                     ,      ENGINE fix of G01's Defl6w_2p split (                    ): this NEW file holds the
   dictionary tail shared by the hw1* walks of Defl6w_2pb / 2pc / Defl6w_2p: dfC27 (Defl6_1p.dfC with one more stop,
   deflate+0x27c; derived, not a copy), tl_st (the state after the four adler bytes, adler := 1, status := 113),
   hdr_st_wd_tl (hdr_st_wd = tl_st of the two header bytes) and hw1_tail (ONE symbolic run of +0x27c .. flush_pending).
   The tail run's five side conditions are proved in separate sentences (symex_open, copied from          's Ifw1
           ,    ). Below: the head of Defl6w_2pb (the r2a text's head). *)
(*                      (E9d-P part 1,          ): the zlib header at status 42 on the dsl plain image for every
   window size 9..15, every level / strategy, with or without a preset dictionary (the twin of        's             
   header run). Generalizes Defl6p_calls.hdr_blk_g (15 window bits, no dictionary). The walk kit is        's
   D6P/Defl6_6p (lines 9..282, verbatim) via                  NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6w_2pa.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_2pt () := KReplay.lz_vm "#%,#C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{o9!s{$FR!s|g8!s|$_1p5HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strmI!ui?!{F]!|T@:ds_pending!xd83and00C56Stdlib6ZArith6BinInt1Z2lt!wo@1!u+y;ds_strstart!tj<3pow!u/>e!s_=mul!u-y>ds_lit_bufsize!t3y8cs_adler!t,y7!wB%m!{`_7BitsLib2BR!#4k`2DP5DPImg5psegs!#8RoFd!supRZ!wVy9ds_window!x^}prev!t+}head!v:~_!|y}<ds_hash!t1$!#;|9x00I!#;|Z6CatSim6msteps!#<mgmkst!{>e6Segs6p7s6p_romC<!swc:Defl6w_2pt3FXG4Walk5tl_st!#E6;4bool00!#46^9!#=b$Tac6reg_inK!t;<list!#?^3!sF31K!t{A2!#63f6BR_out!#?`g;dsl_scalars!swh:dsl_arrays!}%l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#D^&_bufC!#Db7notK!#O|B2!vDf5cell!xyi8p!#<3%!u/<3na!~_?!sE$!#Fml6ZIface7arr_len!s~xget!#L,jprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#<0e<DeflBlkApi6p8zsl_outA!#EHn6RZmisc!syo3CST!uqr5rod!#Xgk!ts%GDo!#OB<sub!|[s3ar!#N&y8cs!z-&!uF<add!sC<6of_natC!#72;length!u2y:cs_out_!#JY{<cs_avai!|H$!#:#76eq_in!#O,o<region_fact!#3[h6zp!#CUc!sr'5zp_in!ufo9dsh_flush!s|o8!#@m$_iC4!zy&9micromega;ZifyClasses;rew_iff!y[$!xP2Peano2lt!siB5mkrelI!#=M?!#]v34Znat5Nat2Z6inj_lt!#bO72eq01!sb>9is_nonneg!}Y<>pow_po!sN'!#PR7!#c^$!#_k<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xr$!#ln=!#M%$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#RDA1!sxA=!sx0C!xo<4find!#:Z;3fs!#8C,5Lists7ListDef3nth!x;=prod!#s5f!#@U/3ZRFK!tAA1!uB=snd!#nt@;bv_unsigne!#:mj6Apip4dp_S!swo7d!#o2$!szo5d!#:tm!sx+za!#J2ip_zalloc!totf!toh8zp_zfree!tne!#xu'9frame_im!#:O82or00C;!t=_2DP2Zd4DS6p=ds!#uw$!#rM$!#V5d4cell!tml<!tm$!#Xb%!s|l@!s|/_buf!#Qwl!#rz`!#CT6apart_ij!tr_:FillWinMem5!sv$!#7Gq:zr_!#I2$sK!#9,96Forall02I!yz_!#gy$8sidecond!#ho`!st+c_deno!{d`!#ic+3mkE!#:'<app!t5i6NoVa!#`-`!ss,2F!#lXi3F0'K!xOo5!st_!$+|,4expr02!tjp1K!$90?5Instr;branch_!sX&!uDo1!uDp3!stf6!~c%!u^r3!w-T!#ivf<cell_read_a!#XP88!#XP$_r!#ND?2!#KUD2!#KUH1!#\z<modul!#`#<9mod_small!#U#A9and_morph!sOB6eq_if!#na88!#VS$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#WQDapp!#RRE8!sJF5!xBE7!xBI3!$#\d3rdnC!|~i2ed!#sbC1!$GV:?!s<26BvBase=bytes_le_to_Z!v{F3!sJF7!#GA75False!#VJ7!#YX:!}1E5Psatz06!sOK4!y2>3Pol!$AtA3!t6K2!u\N1!sRN!tOL5!sOK!{q7!#5v+3!|ZE!sIF5!yKF6!#`%<add_0_r!#F;B1!#EEe9scs!#EFn=!tj%_of_rev!#dy73and!u2a!t=,7pins_okI!#=xn0!xOE4!#59jvv!v#i8vb_go!#HQk8f!sup7rg!su$I!#C[l!#N&f7flat_ok!sqf6sok_ok!#:+J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#:<2!#p]%e!#osEe!#@VA7!#ql%!#D:<to_na!#3ci8!y]&!zTj;!vE&ound!#K5e3cfg01!{If5aview00!tbf9sym!$^4%!thg6sentry!tih!sr'!#N\p:I!vSp!#3lf3run!zoj!vP$!ti%!$[H=N00!#my@5bv_eq!#6?fregs!#6?j_reg!#9fjchang!$AK`!st-sr_pi!$Dw`!~9'sr_id!vMginv!w?i4s_pc!snf9mem!#Dxd!vF+_log!#QD[7CatExec6wbytes!#P2RZ_to_le_!sc%!$6N;div!#jzn=DI_st!#mu'!$5_w;se!t0e!#m-6!u2&b!u,y?!u,-_buf!t4l!$Fb-set!u4y>!$jW+!u3w5wrap8!#xAm;!x;%!#sCi!s}+4FR64!w$y8set!$#r`!$@-Be!v-u<!w,%status!u/z!v6%atus!$:49x!$Q?]!~f67DI_eqs!#hp9f_equal2!$}|x5cstrm!$1ef!$%3+HREGS_via!#k9;tra!#>Xg6s!$Slc!#@@+:!$c%$_sub".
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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* zhdr's level flags and the header word with them (RefDeflateHdr3.zhdr: FCHECK added) *)
Local Ltac zfl_case :=
  unfold zfl;
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

(* =====                ENGINE fix (                  ): the header runs stop at deflate+0x27c; the shared tail runs once ===== *)
(* the engine config with one more stop (derived from Defl6_1p.dfC, not a copy) *)
(*      (         , ENGINE rows): symex_open and ob_sc .. ob_sok are copied word for word (   , same names) from          's
   D17b/J6B/Ifw1.v (        ): SymEx2Tac.symex with its five side-condition assertions left OPEN as goals 1-5 (scs, pins, vb,
   fb, sok); the main branch is finished in the same sentence. A caller proves them in separate sentences, last goal first.
   The engine (SymEx2Tac) is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* run_gen / run_genC with symex_open: the five side goals stay open (goals 1-5, the walk's goal 6); side_left is run_gen's
   closer for a goal left after them (any goal without the run's regs_ok fact) *)
Local Ltac run_genO cfgx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let cv := eval vm_compute in cfgx in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPImg.psegs cv fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Definition dfC27 : cfg :=
  match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.dfC with
  | CFG a b c d e => CFG a b c ((addr! (AddrP.f_deflate + 0x27c)) :: d) e end.

(* the state after the dictionary's four adler bytes, adler := 1, status := 113 (the tail of hdr_st_wd) *)
Definition tl_st (Y : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm Y) in
  set_status (set_strm (pbput (pbput (pbput (pbput Y 2 (a / 2 ^ 24)) 3 (a / 2 ^ 16)) 4 (a / 2 ^ 8)) 5 a)
                       (cset_adler (ds_strm Y) 1)) 113.

Lemma hdr_st_wd_tl : forall X, hdr_st_wd X = tl_st (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)).
Proof. intros X. unfold hdr_st_wd, tl_st, pbput. dsred. reflexivity. Qed.

(* +0x27c .. flush_pending with a dictionary (strstart <> 0): the four adler bytes, adler32(0,0,0), status 113 *)
Lemma hw1_tail : forall regs m1 m Y,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pt.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  ds_pending Y = 2 -> 0 < ds_strstart Y < 2 ^ 31 -> 6 <= PBL -> 0 <= cs_adler (ds_strm Y) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x27c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (tl_st Y)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pt.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_2pt ()) [] "#5JNp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Eg0088S1Ff2f1f0O<g009NS1G!s],5flush!s[$f4O5g00:_S1H!tn%;9S1If5g00<@S1JQ!ux$<cS1K!uf$!v3$LO1S1Mg00=AS1Ng00=]S1OQ15Q1MO2dO3O2g00>@S1Pg00?JS1Qp,1p!uc%RO3Q1Hg00@VS1Sg00A4S1Tf3O1Q!t2&!vr&UO3g00BUS1Vg00C0S1Wg00CLS1Xg00CjS1Yf4O1O2Q1WQ!s2%g00ELS1ZQ1U!ss$1!s%-!s|&[O1S1\O1S1]O1S1^O2S1_O2!u$$EiS1`!tT'!sY,aO1S1bg00FES1cg00FbS1d!w@$!u'&!xm$eO2S1fO2Q1VQ1`Q!tt$HGS1gg00IfS1hf6!sv%i!u%&iQ!tx,!yH$jO2S1kO2O2f6Q!xcHQ1EQ1Ff9f8f7O<Q!vH$KDS1lg00LKS1m!uD'2!uJ'!s+/!s%2!sJ%!ud$nO1S1oO1!s$,S!x-%!s91q!t,7!s/%pO1S1r!sW3s!t^:!sO4tg00MX!ul=O6S1u!v91Q1ff9f8O;!u}%NgS1v!vaM:f9g00P6S1wf8!y`$QVS1x!s2&S4S1yf8O1Q1hf8O1O?!xT$HQ!{$$TRS1z!sD%z!y,&O3!sG/V2S1{!sG%{!sG-HQ1SQ1d!s?%!yg'O3O2!zN&WUS1|Q1>!s%$|Q!~x$!uS%WoS1}Q1mg00Y8S1~p,2fxf>Q1JQ1<!w[=1!s>4\O1S20!w<&2!s'$2!wR1!s@%3Q1NO3S24f<g00Z?S25O5Q!tG'1!tG:!z-2!s>+]O1S26!t&'7!s,%8!tB39!tB&:f0Q25O5S2;!vu&!|%N=f0g00[PS2<f;O1!|3$Q!#5d:1O5S2=!x$'=Q1I!uQ&5Q1M!t\&>O2Q1RO3S2?!sO9KQ13O1!sT&@O2!v:4!v7/!s/'2!w:4!uz%A!sn&BO3S2C!t?<!ss%7O1S2DO1!tL+E!tz+FQ16Q15O1S2G!#6}$\lS2Hg00]LS2I!vC$^YS2JQ2GQ2@Q!s/&>!s/&!t8,1!#8R$2K!t3&!sG4nO1S2L!sB91!#3e$2M!sc;2Q1[O1S2N!sG;\!s?12Eg00_9S2OQ2G!|J$!s$+S2P!s,%Q!|Z$_YS2!v$$S!v`,3f1O2S2TQ1If@f1O2O3!#<s$i201rpB1120!}C%!s$%i211MpB0121O2i221R!s3$2O2f0Q1lQ1mQ1qQ1sQ1tQ!#4L6;f:O;!x2$!#4GM=f<Q1wf;O1Q1x!s,%y!s,%h!{7$!#48+Q1z!s?%!#435Q1{!sB%!#4-6;!#4-6!tvS>f=Q1wf<!tv%!s,$y!s,%hf<!tv4<!tv><!tv;<!tv5Q!#5w6Q1}!wR$!#4L%BQ24f@Q25O5Q!#3IVAf0Q2<f?!#3D&!#3$$!~]%!}J%2F!zK$!yq'!yh%D!yh/!yc5!y^'!yY/!w5N@f?Q1wf>!w5%!s,$y!s,%hf>!w54?!w5>?!w5;?!w57!s{-@!s{>@!s{;@!s{3!x0GFQ24fD!x0]E!x0%C!x0RH!x0U!v:'B!v:>C!v:;C!v:5!s]-D!s];D!s]1!voGJQ24fH!vo]I!vo%G!voRL!vo[{fF!ut;G!ut1g00`9!#70CIfHf=!#GW&aDS2U!sY/fI!sR'fHO8!sK%bUS2VQ1m!sB%fHO4!s>%ceS2WfHO1!s5%eBS2X!sM'p!sM,fQS2Y!tY+fI!w9$g00g^S2Z!sz%g00hhS2[!wT%2ZfIg00j6S2\p,1pO1Q1fO3!#Nc$kIS2]!uy$A!sw&0O1g00kbS2^Q1@O1S2_O3O1S2`Q!sP'fKf1O1Q!s?%!#;-&31x!wN$3!wN/!z7%!v22J!v2+I!v2$Q!v,%!s=$fI!u^$Q2WfI!v$$Q!u{%J!sV&!sC%!uv-J!u[+!sf$Q!ul-JQ!ug3Q!u;/L!u;4!u65!{hGOQ24fM!{h]N!{h%L!{hRQ!{hT!wM2L!wM+K!wM/M!wM$L!wM+L!wM/M!sV$L!wM5M!w<+M!wM3M!wMAO!wMH!tl'N!tl$M!tl+M!tl/N!tl$M!tl5N!t[+N!tl3N!tlAP!tlD!y9GSQ24fQ!y9]R!y9%P!y9RU!y9U!w'$P!w'$O!w'+P!w'/Q!w'$P!w'5Q!vr+Q!w'3Q!w'AS!w'F!tW$Q!tW/R!tW$Q!tW5R!tF+R!tW3R!tWAT!tWB!xZGWQ24fU!xZ]V!xZ%T!xZRY!xZUWfS!vn/U!vn$T!vn5U!v]+U!vn3U!vnAW!vnD!tK'V!tK$U!tK5V!t:+V!tK3V!tKAX!tK@!x9G[Q24fY!x9]Z!x9%X!x9R]!x9U!vb$X!vb$W!vb5Y!vQ+Y!vb3Y!vbA[!vbB!t61Z!s}+Z!t63Z!t6A\!t6>!wpG_Q24f]!wp]^!wp%\!wpRa!wpU!vM-\!v<+]!vM3]!vMA_!vM@!sh$^!sy3^!syA`!sy<!wFGcQ24fa!wF]b!wF%`!wFRe!wFUZf`!v83a!v8Ac!v8>!sf$b!sfAd!sf:!vvGgQ24fe!vv]f!vv%d!vvRi!vvWd!u}Ag!u}:f!#[cPgffQ1wfeO1Q1x!s,%y!s,%hfe!#WT%g00lDS2aQ1mfgg00mMS2b!ti'!#e'$g00n[S2cg00o:S2d!s8$oYS2eQ1SQ1wffO1O2g0111S2f!s:/O7!vU$!t''12IS2g!t''UQ2c!s%$d!#eK$hQ!sw&x!sc%Q!sr&x!sr93US2i!sr-!se+y!se1y!se-g014aS2j!sj$Q!#uv&!v[&1SQ1h!sS$6!sQ%62S2k!sQ$!sH$!sD'!#Pj$17AS2l!sA23!sA%8YS2m!wmMhfg!sg'<g019lS2n!sK$!vf&!uy&!uA&!sQ'5!y|/!|-GlQ24fj!|-]k!|-%i!|-Rn!|-U!xR$iQ!zF3!yC'!xW'wfh!xW/!s5&!y>/jQ!z,0!yx-i!yx1i!s`6!ys:!s`0y!s`0!yn$j!yn9i!yn&Q!yi%j!yN+i!yi&Q2l!s<2!#6r$!y_Nkfj!sb'<Q!yZ-i!yZ%!s,$!u$$!sL'!yZ2!us'k!vU<j!vU1j!vU3k!vU<!s`0y!s`0!vU$k!vU9j!vU1k!v?+j!vU-!s<1!vUTlfk!sb'!vU0j!vU%!s,$!u$$!sL'5!}/QpQ24fn!}/]o!}/%m!}/Rr!}/Zm!xl<l!xl1l!xl3n!xl<m!xl1m!xl3n!xl9m!xl1n!xV+m!xl-!s<1!xlTofn!sb'!xl0m!xl%!s,$!u$$!sL'5!|A7o!uq<n!uq1n!uq3o!uq9n!uq1o!u[+n!uq-!s<1!uqTpfo!sb'!uq0n!uq%!s,$!u$$!sL'5!{]OtQ24fr!{]]s!{]%q!{]Rv!{]Zq!x0<p!x01p!x03r!x09q!x01r!wr+q!x0-!s<1!x0Tsfr!sb'!x00q!x0%!s,$y!s,%!sL%5!zy0!u5$s!u59r!u51s!tw+r!u5-!s<1!u5Ttfs!sb'!u50r!u5%!s,$y!s,%!sL%5!z=MxQ24fv!z=]w!z=%u!z=Rz!z=U!wL$u!wL9t!wL1v!w6+u!wL-!s<1!wLTwfv!sb'!wL0u!wL%!s,$y!s,%!sL%5!yY-!te$w!tO+v!te-!s<1!teTxfw!sb'!te0v!te%!s,$y!s,%!sL%5!y1K|Q24fz!y1]{!y1%y!y1R~!y1U!v|$y!vf+x!v|-z!s<+y!v|W{fz!sb'!v|0y!v|%!s,$y!s,%!sL%5!xa+lf{!tJ+z!tJW|f{!sb'!tJ0z!tJ%!s,$y!s,%!sL%5!xFHp+01AQ24f~!xI\p+01@!xL%}!xLQp+01C!xOUlf}!vj+|!vjV!u#%~Q1h!u#&!vm-}!vm%!s,$y!s,%!sL%5!x7&!t5QA!t:$Q1hf~!t83~!t8%!s,$y!s,%!sL%5!w}JEQ24!v`$!x$`D!x$$p+01B!x'UG!x'U!v^QC!tg$Q1h!vk$!to&g01;<S2o!sG$O1Q1V!sz&!s6+Q2Yg01<QS2p!t1@!t#&BO1O8!v'$!si%!yg%Z!s3$g01=aS2q!s\'O2S2rQ1EO!#\o2!wY$!#iE@!xl,!ty+x!s0+y!s0+h!s0&!xxLI!xx&G!xx`H!xx+F!xxUK!xxQ!sN%f0Q!x4%E!x42F!x4'Q!x/IE!x/'G!sd%!x/-FQ!wu=H!#n<B!t`,G!t`RF!t`'H!sd%!t`-G!t`>I!#k?>!yU1G!yU+G!yU+G!yU+G!yUNM!yU&K!yU`L!yU+J!yUUO!yUY!wf,I!wfRI!wf'K!u$%!wf-J!wf>L!#p#B!tNKJ!tN'L!tS$!tN/K!tN>M!#mB<!y41K!y4+K!y4+K!y4+K!y4NQ!y4&O!y4`P!y4+N!y4US!#3cZ!wTKL!wT'N!w'$!wT/N!wT>P!#qpA!vU&!sf<Q!#qp:!x:1O!x:+O!x:+O!x:+O!x:NU!x:&S!x:`T!x:+R!x:UW!x:[!vl$Q!vl>T!vlIR!vl+R!vl+R!vl+RO1O5f0!sZ2S!sZ+S!sZ+S!sZ+S!wH%!$F?&!#k0&!tb$O1O2Q1cQ1U!$GK,2S2s!w@&!sX/x!sX-!$Gw6!#YS&!sM-{!sM2g01>>S2tg01?RS2u!tp&TO!v9$!s5$!sW&1S2v!t'-g01A1S2wg01ANS2xg01AnS2y!sA%BNS2z!sr/O2O1S2{g01CoS2|!sA/S2}O2Q2wQ2xQ!sf$Q!sa%!tF'O2S2~O1S30Q!s_%!s?-3!u?'`Q1XQ!so$1`Q30Q2{!y;/!{TJZ!{T&X!{T`Y!{T+W!{TU\!#GGS!yZ5V!#_1$!yH<W!yHIW!yH9Q2tQ!y>+W!y>%!y//!x86!sO'!xs$32Q!xn+!s<$S33O2Q!x81!s9$!x8%32!x81!uH7X!uHIX!uHFX!uHKX!uH,4!uH,!s<$S35!uH55!uH,4!zXT^!zX&\!zX`]!zX+[!zXU`!zXa!|o%!wnI[!wnF[!wnK[!wn,6!wn,!s<$S37!wn57!wn,6!z6>!tw$\!twF\!twK\!tw,8!tw,!s<$S39!tw59!tw,8!yeRb!ye&`!ye`a!ye+_!yeUd!yea!wE$^!wEF_!wEK_!wE,:!wE,!s<$S3;!wE5;!wE,:!y<2!tN/`!tNK`!tN,<!tN,!s<$S3=!tN5=!tN,<!xkPf!xk&d!xk`e!xk+c!xkUh!xkW!vt/b!vtKc!vt,>!vt,!s<$S3?!vt5?!vt,>O!~X3!t/7d!t/,@!t/,!$6+$3A!t/5A!t/,@!w{Nj!w{&h!w{`i!w{+g!w{Ul!}h[!vU7f!vU'!vR,!s9&!vO2!sE+g!sE&!#Cf%!sx4!sF&!s&$2!sf6h!sfBh!sf,!wZJn!wZ&l!wZ`m!wZ+k!wZT20!wZU!v41j!v4Bk!v4,g01ERS3B!#7+,w!uu$!sg%S!#}y$!v7&!$8d9f0!$8W'!ur$!t&$7i241z!tr$4frQ2sfEO6!st,m!$9Z=s!su0!$/R&!tr0x!t7+!tr0o!$0O1!th,!xJ%!sq%!tc&o!#@B+fB!tj/n!$1=2!sN+!st0m!tg7y!t6+!tg/20!$%Y1!tg,!sW$o!tg0l!#;D+f?!tg/!$/Q3!sN+!st0!u]&g01En!ztC!%+<'ra!{%/,2HH!zu%!}&&E!sD$!yj$!sN&!%71&26O1S3CO2S3DO2S3EO2S3F!sa-Xp,1SO2S3GQ1`Q2wp,1S!%/`0!%/Z11Q2KO1S3H!ze$!s$0S3IO2Q!t7%JO2S3K!t7'W!{h$!yj&!{b%2w!y{,2s!s^&O2S3L!tl/!x[+!s[,g!s[7M!s[1i!s[3!w`+!#U=$!#@N'2!sj-N!sj1!$KO%O2S3O!sm'!$Kc,!u_'PO2S3Q!sa0!%>_'2S3R!sa&!s:'!vz02N!vU%S!s,%TO2S3U!s~&VO2S3W!s~/g01GGS3X!y8$!uS-!s8+Q3!tA$Y!uH+Z!sb/HSS3[!sb+S3\Q1W!se$!s;'!|4&2v!v40]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3d!#8L$3FQ3d!#7oH26!#7o$24!#7o^25!#7o&23!#7oT8!#7oS!uW&VQ3KQ3c!u`J:!u`&8!u``9!u`+7!u`U<!u`U!uW%VQ3LQ3b!u`J>!u`&<!u``=!u`+;!u`U@!u`U!uW%VQ3MQ3a!u`JB!u`&@!u``A!u`+?!u`U!%1FT!uW&VQ3NQ3`!u`JF!u`&D!u``E!u`+C!u`U!%-vT!uW&VQ3QQ3_!u`JJ!u`&H!u``I!u`+G!u`U!%,gT!uW&VQ3WQ3^!u`JN!u`&L!u``M!u`+K!u`UP!u`U!uW%VQ3ZQ3]!u`JR!u`&P!u``Q!u`+O!u`UT!u`UZQ3]g01I^!#DMd!#Cg$!sN%O2S3eQ1`!s6'Q1K!%F|$3fO2S3gO2p+02B!$dxNp+02S!w/%1w!vI$!#q;&!s0%y!s0+h!s0&!%=`$!#HH'S!$]cD!t,$O1!$]f,!s8+!$Sj,!ss&!$TO8!si4x!si>!$L[8!si4y!si3j!si+!$F/6!sT'!$F2+!sR$!sI$!sE-!$@S%!sB8!zy$!$6ZP2T!t`&!sk+<!#v402!#vh'2!#vh'2!#vh'!sX$!$d~Rp+02X!}-&V!}-`W!}-+U!}-UZ!}-T!xs+U!zSIT!zS4T!yh6V!zS?U!zS4U!si9!zS=U!zS4U!zS6V!zS<U!zS4V!z7/U!zS1!sB4!zSWW!t`&!sk+!zS3U!zS+U!zS+U!zS+UO!$ew:!t'$!w6?V!w64V!w66W!w6?V!w64V!w66W!w6<V!w64W!vr/V!w61!sB4!w6WX!t`&!sk+!w63V!w6+V!w6+V!w6+VO!$fXRp+02\!~a&Z!~a`[!~a+Y!~aU^!~a]Y!y\?X!y\4X!y\6Z!y\?Y!y\4Y!y\6Z!y\<Y!y\4Z!y@/Y!y\1!sB4!y\W[!t`&!sk+!y\3Y!y\+Y!y\+Y!y\+YO!$gH8!t%$!vI?Z!vI4Z!vI6[!vI<Z!vI4[!v,/Z!vI1!sB4!vIW\!t`&!sk+!vI3Z!vI+Z!vI+Z!vI+ZO!$gxPp+02`!|}&^!|}`_!|}+]!|}Ub!|}]]!xo?\!xo4\!xo6^!xo<]!xo4^!xS/]!xo1!sB4!xoW_!t`&!sk+!xo3]!xo+]!xo+]!xo+]O!$h_6!t#$!u\<^!u\4_!u@/^!u\1!sB4!u\W`!t`&!sk+!u\3^!u\+^!u\+^!u\+^O!$i-Np+02d!{K&b!{K`c!{K+a!{KUf!{KU!x&'a!x&<`!x&4b!wf/a!x&1!sB4!x&Wc!vf%!sk,!x&3a!x&+a!x&+a!x&+aO!$id4!s}%!tj-b!u-1!sB4!u-Wd!sp$!sk-!u-3b!u-+b!u-+b!u-+bO!$j,Lp+02h!z0&f!z0`g!z0+e!z0Uj!z0U!wT'e!w8/d!wT1f!sB/e!wTZg!v:%!sk,!wT3e!wT+e!wT+e!wT+eO!$j]/!sx%!te-f!teZ!sc$g!sk-!te3f!te+f!te+f!te+!%8T%!y9Jl!y9&j!y9`k!y9+i!y9U!%8YU!w3$i!w3/h!w3Zk!us%!sk%i!w36i!w3+i!w3+i!w3+!%6,%!tGV!u9$k!sm&j!tG6j!tG+j!tG+j!tG+j!$SZL30!xR&n!xR`o!xR+m!xRT32!xRU!vmQn!tg$!v;&l!to+o!sB$O!$f:/!s6&!$YrK!uf$8!uy$!sd%!y~%Z!vq&!$UD:30!$k1M!tb%x!s0+y!s0+h!s0&!x\L4!x\%32!x\_33!x\'31!x\U6!x\Q!sN%f!$k1%30!wu131!wuQ30!wu&32!sd%!wu,31!wu>3!$k1K32!t`R1!t`'3!sd%!t`-2!t`>4!$k1K!t`%x!s0+y!s0+h!s0&!yUL8!yU&6!yU`7!yU+5!yUU:!yUY!wf,4!wfR4!wf'6!u$%!wf-5!wf>7!$k1i!vB$!tN$7!tS$!tN/6!tN>8!$k1I36!y4+6!y4+6!y4+6!y4N<!y4&:!y4`;!y4+9!y4U>!#3cZ!wTK7!wT'9!w'$!wT/9!wT>;!$k1D3:!sf><!$gCG3:!x:+:!x:+:!x:+:!x:N@!x:&>!x:`?!x:+=!x:UB!x:[!vl$<!vl>?!vlI=!vl+=!vl+=!vl+=O1O5g01K4S3h!v4C!#zm=!%]i&!s%%hO1S3iO1S3jO1S3kO1S3lg01LIS3mg01M4S3nQ3l!sV&3lO1S3oO1S3pO!&P{$bQ1KQ18O1S3qO2S3rg01MLS3sg01N1S3tQ1SQ3nQ2xQ1Wg01NPS3uQ3lQ1bg01O2S3vQ1SQ1bO2S3wQ3pQ3qQ!s:%!sw%xO<g01OLS3y!$Hn13>!$Hn$S3zO1!$>j&xQ3zO1O2Q3yQ!$jX${!sA&30O2S3|g01P1S3}Q1UQ!$Bm$~!$AL%1UO2S4!$JD&3C!uX&XQ3D!x^'S4!x0&S42!$?I&!s\$3g01PYS44g01Q5S45!t,%f1O3pB0000i252Ha!yT$5S46Q43Q44!t9'!t-+!y/$5S47Q!to%1jO2S48Q!td+1j!td+1k!td,9!s/':!t#&!tO%1j!tO,!tI';!tI0!sk,!tI'<!tI'^O2S4=!tI-^!tI,_!tI,>!s/'?!tI1^!tI5@!tI1_!tI3Af1Q3vg01QYg01R?!v}'O2Q40eS4BO1S4CQ4>f4Q!s3%DQ49f7!s3&EQ41Q2Og01R`S4FO1g01SLS4GQ!s3'lS4HQ1S!s3$TJS4I!s3+hS4Jg01ULS4K!s;'V7S4Lg01VVS4MQ4Mg01W6S4Ng01WVS4O!$rL$XAS4P!{%+4Qg01XdS4RQ!s<%!{'$4SO4g01YKS4TO7g01YkQ!t6&Q4NO2S4Ug01ZMf0f2Q3vQ2Hg01[?S4VO2S4WQ1H!s9&_f0f!v,$VO3dg01\K!tH$Xf1O3O4S4Xi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3rf0i297__arith!s<$9i2:7__sat16!s7$:i2;!s7&4!s7$;i2<!s7&2!s7$<i2=!s7&1!s7$=!s='>!s=&3!s7$>!se'?!s=&5!s7$?!t5'@5cstr0!s5$@i2A4cstr!s4$AO4O>Q2Z!#5K$g01\jS4Y!ut$Sg01]GS4Zg01]cS4[!s<%O2S4\Q3lg01^CQ1E!#6#$2sp!#6+0O6S4]g01_VS4^!s`%!z6$XO4S4_O4S4`O3g01`6S4a!sF&4`O3!#89$1!$29$!#bm%g01`SS4bQ1<f0O2S4c!|A%4cQ3!{-$S4df4f1!&dr%2S4eO2i2B2Hx!|2$B!s+$!t#$4d!#9:/B!#9:0!sQ$1123Q!#8[`3oQ3mQ3n!s/$!#7y&K!&S3$4f!z{&gQ3sQ!#7o0Q3uQ3oQ4f!#7Q%4fO2!#7b&xO<Q!#7R4@!#7R%4h!#7R-4!%j>$3{Q3|Q3~Q42Q46Q47Q48Q4:Q4;Q4<Q4=Q4?Q4@Q4AQ!~]$Q!~V$Q!~O'!~=$Q!~E&Q!~@&Q!~;&Q4J!|y,LQ!~#$Q4NQ!}u$!}Z&!u4$4RQ4SO4Q4TO7Q4UQ4X!|R%!|F%!|=&4gf!z[%9!zp%!{5%!{R%!{^/!{S/!{H/!{?%!{76Q!{2'Q4ZQ4\!v{$]Q!z>%iO3Q!z9,i!z91!$Q%+!z'/Y!z'%jf6f1Q4e!#@E%!yu/j!yu0D!yu:g01a=!yk3HPO4!#8W$p,1SO2g01bN!sK=!$T3,g01cb!sP83\g01e4!sl9!$W]%g01fFS4!%jj$!yN$1WQ!s5+!&ik,;O1S4lO2S4mO2!tD$gU!t$ChgS4n!t$1!s5'Q!sm+j5!|{Sp,2HFO:g01kJS4o!$U~%!%F_'!$Z|12Q2M!$Z_%4!&j5%S4!}:$rQ4qO2!sW6!s%3;!s[%s!$[X34tO1S4uO!#@F$!&jL7!&fH1!sD+n!ss3!s$1Q4rO2O2p+03F!&d1:p+03K!%1n+=!#HC%L!&_i%3q!&b8$4vO2Q1P!yn$!$j$&!sU61U!sU&w!sU$!vn+!xc%xO1S4y!sd>KQ2DO1S4z!sl&{O!&cU$!sT;12!$_P$4|O1S4}!s\&~!ty&!$CZ%!&\#Lp+03O!#L_%M!#L__N!#L_'L!#L_T!&JQT!v=/NQ!wrBOQ!wd$!wO7OQ!w99OQ!vs<!sg1P!t&=P!t&:P!t&9!wuJS!wu&Q!wu`R!wu+P!wuUU!wu`R!vP=S!vP:S!vP;!se1T!se:T!se7!w5JW!w5&U!w5`V!w5+T!w5UY!w5`V!v3:W!v37g01kd!s\$!uI++03Up+039O5g01m;S50!#z$$3V!$m04!#7]$L!#77+S51O2S52Q3jQ1Y!ss$!#V<%nC!tT$!t6/Vp+03:O5Q!t1+W!t15LO1S5!'$E$54O2S55Q3pQ1T!sg$!t&&o!t8$X!t&/Wp+03;!t&/X!t&/9O1S56O2S57Q3p!$lV+5g0213!sX&Y!$'s:3XO1p+02SO7!t-,Y!$lP9oO1S58O1S5!tC$:O2S5;!u:$g!st,!tI&2BS5<!#YYbdO1Q3k!#H+%!s7,O!#H1'3O1Q3fO2S5=!#H-8!s['!sS+!#Xw$!s4%O2S5>!t/$!#HQ&!sr%?!#HK7Y!uR$2S5@O1S5A!#HN+5@!s>%B!#HQA!#Ui$4lO2S5C!#Ui+4l!uF&XQ4m!#Ui'5D!s/'E!#Ui/4l!#Ui35F!#Ui/!sk,!#Ui%5G!#It85DQ4EQ49f:!#UR$5H!#J%i!v}-IQ!#Ts+!vz$J!#J<B5=!#J<&i2C!#R?$28!s7$Ci2D!s7&!sY%Di2E!s7&!#SY$Ei2F!s7&!#SY$Fi2G!s7&!#SY$G!s='H!s=&!#SY$H!se'I!s=&!#SY$I!t5'J!s=&!ts%J!t]%!s+$!#KN'!#Oj&kQ2cQ3pO1S5K!xG%3fQ4zO2S5L!#Oj9!z?$5?Q5KQ4z!#Os&!sX$MO<Q5AQ!yqD5CQ5EQ5FQ!xZCQ!xSf5J!xC,!tu%N!xCDL!#OY/!vY%D!w;%!wX%!s+$G!s2-H!sD-I!sV-!wC8O@g023WS5O!#Oa%!~V&g024d!#W]?5P!#P/$5Q!#PC&kQ!s:+RO2Q!#4til!#4t2l!#4t01bO2S5S!#4tH5>!#f{$Q3w!#4Y7Z!#4Y&TO1S5U!#4Y,T!s>%V!yf~!yfU!#3'$Q!y[DS!y[~!}x-lQ5KO2S5W!wf$b!{J&X!}s:!wN&!}s&5MO<S5YQ5UQ!w'~!w'V4QQ4RQ!}`FX!w'yS5Z!s/$!}c$Q5OQ!}#,l!}#,[!}#d3k!|z,!s2$!#7&'!|p%\!#7&A!|f@!%O0%S5]O1S5^!|f-]!s>%_!#7N~!#7NY!|fE\!|f~!|f&5WQ5XQ5YQ5^Q5_Q!x{4RQ5[O2g026>S5`g026_S5ag027mS5b!#En%]g0299S5cp+03_g02:CS5d!wh$JQ!y=$!s0&Q4x!s9'!$r{%!s=%!#FR'!s5%!%4n'!sD&Yp+03\!s6,!#FT&!%R`$5e!s>'T!sN+O!wB$!':8-O3O3g02:`S5f!s0$;mS5gg02=6S5hO4S5iO3S5jg02>@S5kg02?NS5l!#yI0!s%[5KO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65Q51Q3jQ!u?5!sF%6O1S67O1S68O1S69O1S6:O1S6;O4S6<Q2JQ!x]$@\S6=Q2Rg02AjS6>Q6;g02B\S6?Q1XO1O4S6@!sT%Q5kQ5lQ!sw%AQ5:Q3p!tN&!t%%BO1S6CO4S6D!sX,65Q54!sP-!sK$EO1S6FO4S6G!sP16!sP&!u#%HO4S6I!tz+CjS6Jg02E8S6KQ6!#_g$!#aJ,4|!#PZ'6LO3S6MQ6Kg02FDS6NQ6HQ6FO2S6OQ1XQ1eO3S6PO2S6Q!tQ&6JQ6KQ!uP%1KQ4pO1S6RO3S6SQ!sP%T!sP-SQ6MO2S6U!s:'=Q4Vg02GRQ!vY&!s-$!#Hh%1S6VO4S6W!sT/Q6>!sR0!w5&XQ2OQ5aO1O3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3S6`O3S6ag02HDS6!}q+Q!#SP-\O1!s0,f6g02ITS6c!};11!#VM$!s9']O1f0O3pB0124!#7B5!%]S%S6dO1S6e!#7B+6d!s>%f!#7Bq1S!#7E2g02J2S6gQ!%xM$S6h!#7OGg02JPS6i!ub$3O2S6jg02K3S6kQ6j!#7dAi2K4__x1!v6$KS6l!vV+f0!vN%1!s>$mf0!vg&kO1O!#L{$!#8>wg02KZS6n!x8/!#mk$cQ3qQ2xQ3jO1S6oO2S6pO2S6qO2g02L:S6r!s[-6qQ3mQ1!%Ds'!s?'O2S6sQ1W!sQ0O2S6t!#_=$!sC3!tK/1eO2S6uO2S6vO2S6w!tH%]S6xQ6sQ6t!s+$wg02MFS6y!s4$sQ3vp-0Q6sO2O3Q3s!w#$S!t3$Sf0!#rl&W!s=%g02MlS6zQ1W!#z<$O1i2L1y!sM$L!sS%S6{!{n7!#WB&!u_,Q6qQ6vg02NJS6|!tF'!s%/Z!tR0!s19Z!sS&!t,$g02O0S6}!t|+OSS6~Q1Z!t|&4O2i2M1m!sc$Mi2N1n!s1$NS70!vf$U!tu'UO2S71Q6pQ6uQ!tl9c!tlFc!tl/Q!tg'Q6~Q1c!tb,!t]%!tX'2Q3q!#{l$Q6oQ1eg02P7S73!#C^%!s%%2xQ2x!tD:3t!t>&2xf0O!#b`&3S74Q3jQ1e!uZ'eO2S75O<S76OBOBO<O6Q6eQ!#3QC!#[0$6uO2!#[,+!s4$!#[,$6v!#[,'77!s/%!#[&/6u!#[&2!#[#/!se,!#[#$!#4hJ77Q5HQ49f=!#[6$78!#4u8Q!#4f+g02P\S79!#4k6g02Q@S7:!#5/8!#[lEXO2S7;Q4R!#5<+S7<!saA6jQ4Rg02QdS7=!sr-!zL$>Q10Q1]O1O3!sv+?O7Q2^Q4MO1Q!tzW7;g02RGS7@!tt/A!ttFQ!to%!td&:!td0BO7S7CO8!#7|:!xd$!$3]$!#|L%f0O2S7DQ1Wf0Q1_O2S7EO!%bD+f1O2S7FQ1Wf1Q!'h5$!y9-K!#8K'nO1p+03iO!#^^$9i2O!#]q$3!#Iy$O!#7w,!#8a_i2P!#^r%!#9\$P!t,-!#ZU+3O6O8Q1|Q4G!'FX$7GQ7G!#p+&?Q7GO1S7Hg02RnS7I!#?3%^Q1PQ2wg02T4S7JQ!#J/$`Q!#J&s]!#J&4]O1O1S7KQ!#J&-]!#J&<Q5fO3Q5gQ5hO4S7LQ65O2S7MQ51O2O1Q3jO4g02U>S7NQ7G!xU%O!#oX%Sg02U`S7Pf0O1Q7JQ7LQ6;O2O3O2i2Q2bs!y?$QO2eQ!#M<+Q5iQ6<O4eQ5`Q5aQ5jQ6@Q6`!#4iG!#A<Qp-0Q!#3H?Q!#3C8!}B;7<g02V]S7Q!sE7f3O6S7RO7S7S!~4'g02WAS7T!~9U6jQ6kQ7;!}L&!zI$!}F@i2R4__p!#BJ$R!uq&1VQ7D!}5%U!#BW%1Q1XO3g02WeS7V!}>+!}D+!s+$Rf0!#@7+kO1!~3$!s5,p+03fO!#hl$!#C-w!$4%&SQ7J!yH$;O2!s1'!#Is%2S7WO3O1!ys4@!ys1DQ6_Q!#Ia-;Q3pQ5eQ5ef3Q!#IN$5!%%9$!t?%K!#I@,!zSvQ6lQ!#Fo$!}l'k!}l%X!#Fw~Q6n!u\$!#Fk1pO1S7YO2S7ZO2S7[O2Q6rQ5eQ7[!#F_/5eO2S7\Q1W!sC%O2S7]!#80$!s<+!t&/3qO2S7^O2S7_O2S7`O2Q6xQ7\Q7]!s+$`Q6y!s/$\!#F@%7\!#F@A6{!w{%!#A5%5eO2Q7[Q7_Q!#ET^!#Dg'71Q7ZQ7^!#D\_!#D'-7YQ3qQ!#C~M74!$AV,S7aOBOBS7b!#C^K!zF;!#Cv$!wS%c!#Cy+7!$Nk+7!$Nk+7d!s/'e!#C|/7!$Nk47f!#D#/7!$Nk27gQ4CQ7dQ4D!{o$EQ5D!#Cj$Q!#CcE!#7A;C!#AhB!#A6R<O3S7h!#6f&7S7i!#A1J`!#A1'j!#A1%kO2S7k!|#&!#A#%!$>Z$S7l!#A&2!~^'n!~^%mp+03g!#A2&!s+$!#A#k!s+$!#@tA!#@l-7HQ!#@_2!#=x&AO2Q5:!#>]$pO4Q!#>N+Q!#>I0C!#>I$!#>C;D!#7N0GQ6^!#7N/!$,W,\O1!s0,f5!#7\%!sB-!#Z+'!#A$&!#7j~!#7j-Tp!#W[~!#W[$Q6n!ub-!#7K&!s8/!#W30!s?'O2S7n!~A$!sc0S7o!z_&!sC3_O2S7p!#7Q%nQ7o!s+$pQ6y!s/$n!#7Q&n!#7QD!w~6!#Qn&!tm,!#7f%!#5:e7cQ7eQ7fQ!#3{GJQ4Fg02XBS7qg02XnS7r!#FN$YWS7s!s1%Z@!s-&a!$+^&7tg02[?S7u!sl$!'C<%2S7vO3Q!s;&dO2S7wO3S7xg02[hS7yO2!#5=&O3S7z!#5BM!#DOF>!#Nu'{!#5o+!#4pH!#_n$Q1UO3S7|Q!#4O4!wp$!#NS%jO2S7}!sj$!#4J~!#4JZMQ54!#4BEF!#4BAG!#4B0IQ6]!#4B/!$9|/!s/+f4!#4@%!&#Z+!#4?&!sI+!#4>~!#4>+!$;g'!#4=~6n!u_,!#4<&!s7-!#4;%3OQ1W!sO1S7~!#4$$!sB3_O2S80!#4#$3OQ7~Q3OQ80Q6yQ3O!s%$vp-0Q3O!#4#D!wc4!#_3&!&+Q'!#3|~!#3|=!#4#,\TS81Q7vQ7qQ!#4$&]!#3u%]!#k0$eO2Q7wO3S82!sI%!#3g%3iO2S83Q7vO3S84O3Q7yO2!#3i/85!#la,^RS86Q1SQ!s+%!#lm$2O2S87f2!#}H&O4f!#}T'O4S88!#R~ZA!#maB_0S89!#4l$g02_SS8:!s4$!uk%7O2S8;!#^t&eO2S8<O3S8=O3Q7@!#]I/26!ub%!#5U'8?O7S8@!#5Z+!#6QU4QQ7@Q8=!sz+A!#6Q/!#T0DS4__x!#3d$!#JX'VQ7jQ1`Q2wf0Q1cf1!uP&B!&3\&8CO!$Yh$bQ1cf2!sE&!s@$E!#E=+2O2Q1Wf2!#D}%!#Tf9Sf0!+#y+!{Z+p+01Xp+03hO!$?1$!#7h~!#7h]6!#7hEH!#7hAI!#7h0QQ6\!#7C&!&7z-!#AZ,8F!xj$!$_`%p,1SQ6LO2S8Gf0O!&9K'!sc4]O1O!ws'H!s_'3qO2S8I!$Of'!#8<`1!#Q;02JQ4FQ81Q83!#3@'Q!~~3kO2S8JQ84O3S8K!~~+S8L!sf&!s`+!sW&jO2S8M!s:'s!s+$t!#@]&hO2S8NO!#3v&OO3S8P!sy$S8Q!t_'!s/+L!s/4!sJ8!#4X&!#bj1!#AN&!#4^%7f1!#4c/4O2S8Rf3!s;&!#4]%f5!sK05O2f5!#4y+O4S8SO4O4!#5#Ag02`6S8!#`5U!#4|%!#4n$!+UX%2S8UQ!#5//4O2Q!#4y$VO3S8WQ7@!sA&3HO2S8X!#|6'!t:E8X!$K9&TO2S8YO3S8ZQ7@Q8U!#Qz'!#5\B!u`^j!tL'IO2S8[O3S8\!tL$!u:J!ty$!#nk'!tyz\!v-0!sSBW!t`0S8]!tcE!#9<FV!sw+^!su`!yY&1!yr+_!#In08`!t,+!xEf!#5P$aO3S8b!u=$!z2%UQ8_O3S8c!zgOc!{Z&d!so,6jQ4SO3S8e!xo+O8!s$'!#<L@!#<D$i2T4__x!#Gr$Ti2U4__x4!s4$Ui2V4__x5!s4$VQ!#6<1!#8/&f1Q1cf3!#7`%fO2S8gf4!#87&f4!|f$f1O2O2!sZ/!{V%hf5!sP+5!sP82!sP$f3!sM+3Q1cf5!t=$O2S8if2!sW$!#>/'6!sA+j!#NQ%6!#NQ$8k!s|,5!w_$Q2wf6f7O2S8l!#:8'8l!uA&m!tc&q!$b^&!#>`/!s+5!#>r'!s+$T!s+$U!s+$Vf0!$^`,!+af+Tp+03g!#??-,1Sf;f<f=p+03ap+03cO!$za$9i2W8!%'H$7!#m?$Wi2X!s8'!#?m$Xi2Y!s8'!$W:$Yi2Z!s8'!xr%Zi2[!s8'!x~%[i2\!s8'!$Y2$\i2]!s8'!#@i$]i2^!s8&8!#y2$^!#@#-!vV$F!#}{$8ng02`ZS8oQ8FO1S8pO6!w?+!#n2&5O2S8q!|+&r!s?-OO2S8s!sp&t!w[,s!w[&u!s4$!#j/%8vO2!#@A5Q!#@A0TQ6[!#@A%!#@%0!wZ,6RO2S8w!#@-&8HQ5;!#?Z~!#>r2lO2S8xQ8O!#?F%S8y!#=v&!s/>!#@G98xQ8KO3!#L9,!#@vFoO2Q84!s]-S8z!t|38JQ8P!sG&!s|'z!#?fJ!s+%S!#M<1!s=&Rf3!#?L-!#MFB!#7?98]!#7BI!#=|${!#:t/S8|!#>#~!#9m$53O2S8}Q!#>#$~!#;p/!slB!t|%}!#>#~Q!t`%!#>#O!t`O!#=OC!#<jqRO2S90O3S91!ty$!#<\I!#<N1!sr$5:O2S92O3S93!#<YY!#<Q$!#<I$!#<A>8g!#M>+f0!#Em$94f1O2S95!#;a-5!#;a$1!sS+1!sS&6f5!#<306!#<3/8if6!sF$8jQ!#;[1RO2Q!#;R&!#;G&5:!#;Gf!$sL$!#;B=!#74'!#;G:!#;;$!#;/$!#:{$!#:o$!#:c$!#:W$!#:K$!#:?58nQ!#:#7AO2S97!yA&8Q!#9i&!#9^$97!xf&9!#9^7T!#9^0UQ6Z!#8ye!#wi2!#N},!#\A+9:!#5yY!#E>FUQ8[!#[h$!#4J+!#5s/!t&W!}9&!t0'4S!$;#'!tbKa!tb%!}60!}-G!|k1h!|k$!|W1!#>?%9;!#EG%q!#E$&!s5$!#DX&1!x{&<O!$;v1!#[p&!{I%!{+'<!$1F/!zv[!tr%98Q8v!zX&rQ!zM:U!zM1WQ6Y!#j:w!$bEB!$6\V7;Q6kQ5I!xI'6!$b^;!#z6%X!$WD'3Q!$64&f!$bw}!$5W,W!#3B&VO2!$5G7W!wO1!$Xa'!#wW&XO2!sr-WO3!sh4XO4eg02a;!sj%O2O6!s$5g02a\S9=!s`/!$Z?%<Q6aO3O4S9>eQ9>g02bi!sq$!t5'^Q7L!+v9$5a!tp$!s/%!$[$'!$[_'!$[|'!$\W'!$]i%Q!$^<'!$^o'!$_R'6<!$[L+!s$5S9?f0O4Q!u0+^Q7LQ9?O4S9@eQ9@g02d=S9A!vC$!%1>&aQ4vO2S9B!%:_=aQ4wO2S9CQ4yO3S9D!sG6{O2S9E!+{R$9F!sG6~O2S9G!%2O1S9H!sQ52>O2S9I!sr&JQ44O2S9KO2S9LO2S9MO2fBQ9AQ9DQ9Mf>!s1$FQ9Lf:!s1$HQ9Kf9!s1$JQ44p+03[Q1NO4!s$'!tA,!um$Q!$F<'a!$F<t^!$F<4^O1!s;,T!sK+O!#9{$!#Ie2!$F9/9NQ65O2!wk19C!u;&9NQ5lQ66O1S9O!sL4E!sL,6AO2O1S9P!sG0G!sm17O1S9Q!sm4IQ!s]$4!'ET,S9ReQ9Reg02dXQ9N!x5&JQ4[!#p]$efS9SO2S9TQ!%VX$9SQ3qQ65O4Q2JQ!s=/1UQ9O!s=54zQ6A!s=6}Q9Q!sk6M!sT&OQ9T!vr/S9UO3S9VeQ9VQ9AQ1VQ3GQ1Wp!%830!s%~!s%N4tO1!s$?S9WO1S9X!sLA!s$CS9YO1S9ZO2S9[O!$R'$!$0q&4xO2S9\Q1WQ4xQ!sJ%]O2S9^!sM&3e!v[$!{|&1bO2S9_O2S9`!sG'RQ1!&Vw+!si&aO2S9b!sH'!#|R0!sH%cO2S9d!tZ0!|]%_O1O2S9eQ!$I+'_O1Q1KQ!v&%fO2S9gO2S9h!sc1!}2'!'Bg$9iO2S9jQ1WQ9i!sd$XO1S9kO2S9lO2S9m!sd1T!tI-!$3S,_O1Q!tA%oO2S9p!#4X%qO2S9rO2S9sO2S9tO2S9uO2S9vO2Q9AQ3GQ9[!$j[5!'Di%S9wO1S9x!tK&2xQ9w!s>%y!$PE~!$PEeAQ7RO7S9z!#QF+A!#DzGRS9{!$O0,j!#NS$|Q7F!#D>3RS9}f0Q3!+v'$+01h!$N^~Q9xQ!w=~!w=iR!#I`A!#m|$!#kO'9~O7S:0!wj+!#lD@j!%8u+!}Q$:1!sn':2!xJI!xG+f1Q!#T''!'6S':3O2S:4!$Dq$!t0%5!xc5f0Q3G!x`~!x`,O4Q9AQ9^Q9v!s/$\Q9]!xt~!xtl!x4@!%=}%qO2!#Q407R!#Q4,!#JgB7@g02g4Q!#Z]-4lO2O3S:6!#K#&!y$QQ1`Q4qf0!#Yd+1XQ2qf1!%H/$:7!#Ow5!xz$E!%_1&1l!~]~!~]~!~]~!~]26j!~]0!x_K:6Q4RQ!~L+!~IWf0!'<_%Q1WQ:7!~<$!x=8!xt$!x@$O2!xG~!xG-!~D&`Q9uQ9AQ3eQ9_!x[wQ9{Q!#:N$g!%;8'+01N!zs~!zs~!zs~!zs8!%Pv'!zsK!#:L%Q!zsbf!zs&f!%IH$!#418e!x?~!x?1!zk&bQ9t!zk$RQ9a!zk~0Q3!&}1,+01T!#B@~!#B@~!#B@~!#B@/{!#B@0:8O7S:9!zr+!#A`Y94!#AY%:O2S:;Q!#AO:R!wt~!wt2!zI&dQ9s!zI$OQ9c!zI~0Q3P!$Cd0!zI~!zI~!y;$!$Ku'Q!$K?\!$w784O6S:<Q8?!#xzEA!zT0!#v`M!z\+!z_$2Q8CO2Q8E!$H{$!#=q/!#td6!zg$O!$I&@!$0%$!zv~9hQ9r!s/$eQ9g!#4$~!#4$TS!#S:S!t:&7U!#S,7!$zw-n!$zw0!%,U'!#7}~!#7}~!#7}l!%3`/!#RgLfO2!#8:'=!#8&T!%2S$Wf!#\+%:>!x,<X!wy,!x,~!x,5!|>&mQ9q!s/$jQ9l!#86~Q1WQ7mQ1kO2Q!$s#&!z\~!z\~!z\pB!z\Xk!z\+!zYVk!zY+k!#Nl<1XQ7m!wq~!wq-!zH&pQ4!s/%nQ9o!zHx1SQ!$nsO!$nF-A!$nFF7!#cV2Q!$m~/!{I~!{Ik!{FZ!vG,!#6'D!vG&!#5i0!vG~!yw$!#xj-!#xp,!'m}'2gWS:?!#xr%b!#xrt_!s6+9i!#xf/_!#xfJ:@Q64O2S:A!#Yd%AQ9ZO2!#r,1:?Q:@Q66O2S:B!sO&B!sO>7O2S:!&Z[%:CQ1b!sO;8O2S:D!sO&D!sx>9O2S:!#;D$Q:E!sO>:O2S:F!sO&F!#<`$!sO8BO2S:G!sO&G!#5S$!sO8EO2S:H!sO&H!sx'!#ze-!s$%S:IeQ:Ieg02haQ:@!#zf%3tQ1SO2S:JQ4^!%4Z%64Q9ZO4S:KQ2JQ!s@06!s@&L!s@47Q1bO4S:M!s@48!sZ&N!s@49!s@&O!s@4:Q9fO4S:P!s@4BQ9kO4S:Q!s@4E!sZ&RQ2OQ:JO1S:S!yu3S:TO2S:UeQ:UQ1NQ44eQ44eg02j0!{o&c!{ou`!$%c4!+:W%!{{-`!{{JQ:!wv$VeQ:VQ9Ag02k?S:W!$/C%b!u<&d!u<ua!u<5a!u<4a!~9LXQ4^g02lMS:YQ2HQ6MQ2RO4S:!y%$[Q1VQ!uL-!sU$Q!sP&S!sP&\O4S:]!sP?P!sP&^O4S:_!sP?K!%kD%1KQ58O1S:`O3S:aQ4VO4S:!{A$c!sfBO!$8v/S:d!sc&eO4S:f!scE!&&L&UO3S:g!sc&!vJ$i!scE!->v'!%ja$:jO3S:k!sk&lO4S:m!skD:j!%lZ$:n!s^&oO4S:p!wQA!sP%qO4S:r!w#D3qQ2LO3S:s!s^&tO4S:u!$#H$:vO2S:wO2S:xO2S:yO2S:zO2S:{O2S:|O2S:}!$#R$!#5Y$8IO2S:~Q1`Q8GQ4m!&lC%!$#e0a!$#e%;0O1S;!&\I,;0!s>%2!#GW~!#GWM!$#F,!#tbDQ!$eY'S;3!#G6O9|!uy'wf1!$]o$;4O2S;!#_m9!$#x'jO3S;!t+%!#@@wS;7Q;1Q!wV~!wVQ!$#2J!$k0$!%Dq+!wSO:4Q!$J2'LO2!&@n2!#~e6!wM$!$dg$!#Dg{!#?J&!$Qo$:X!$dp$;9!yE&:O2S;;!u0%Q;9!u1,O2eg02mYS;<!s\$MO2eQ2Hp-0Q4a!~g&:ZO3g02ndS;=!#30/Y!sG-S;>O4Q!sl%;>O2n010!s#$20101eQ:[eQ9AQ:]Q:}!~n,5;O2S;?!~n$w!t_$S;@!yj~!yjU!~BQ!$Q2'S;A!~BY9<O2S;B!yi9!#ou0V!#RM~S;C!~:~!~:V9!wNI!$VE$!~:+S;D!~=Q!|3$9;!zJ&E!#oOFVO3S;!w#%!~>~!~>3AO2S;G!$Vq$;HO!$oo&;G!$`3$!%Q{%;Ie!}K&6S!~97\O3Q!~4;\O3S;J!~4,J!~46]!~4%_Q:|!%1l;a!#=L$KQ1!%6\/!sP6b!sP%L!%<=$!%67&0124!#39+;KO2S;M!ue'K!sR,S;N!zq~1!$qR38NQ7x!$oT'!{8%O3S;O!{=+!$_lD!$?h<:<O7S;P!#pVB!#;/@U!%$I0;Q!#@?O!$ot'UO3S;R!sl+S!#qf\Q7jf!zV$T!$|j%2!#Gd$;!&J5'wf2f3O2S;V!#r$FP!yP%40!#r$1Zp+03lO5S;!$_?$!#5zyX!z/~!z2/81!z+$!$wq4M!zJ-v!#Nt%!$wE%;Y!zS/Z!#xC+!%E53!w5$[!%E5;;\!#xtp5O6Q8?O7S;]!#xtM!sH:!{9K!{3%;RQ8<!%Es%!#8q+^!$qZW!{>/SQ1Vf3!#DH%0Q8D!$DD&;_O2S;`!{C$bQ8fO2S;a!{a&3!{a&b!#5f'f3f4O2S;c!#5'-d!{l2!{r7T!{x,O!$pS2!|&9j!|/%7S;e!u\$!#:Xz!#7J%XO2S;fQ8oQ;KO1S;g!'kZ$!#:s2OO2S;h!sU&iO2S;!#8{&;h!v2/kO2!#:v'P!#:v6^!#:v=^O3S;l!#:v+l!#:v5_!#:v$cQ:{Q!$YU$!#F/%!%3U'p,1SQ:`!#:F'!sJ&54!s;$S;mQ!'7I%2onS;n!tY+1PQ55O1S;o!%G_$4VO3S;pO2!#3QvQ1!$Rup9~O7S;q!}K,!&/&W!$|,6!{^$rO3S;s!}N+t!~1G!si+!w=%u!~<2!#OEDQ!#?}':3O2S;v!zW/f1!ti&wO2S;x!~@&1!xg/!}I/!$rB$!#O[$2S;y!t6$!#peyAQ;mQ;p!yMx!yJ3!&U@O;rQ7@Q;u!wH&!wD;Q;m!$qG~g030nS;z!#e=+5Q3p!#Pj~!#Pj^;t!#P=R;x!#Kb4Q!#[4~!#[1~!#[1|!#>5$s!%FD$;{!#[?dQ;wQ3q!#[@;Q!#[0~Q3mg032CS;|!%o5&!'C&%`!&yJ+qO2S;}!&b7+;|Q2xQ1`g032]S;~!s`+!&l--!'C-+!#3U~!#3UW5IQ7@!'BgE;}!#3U~O4S<0Q1!'BB&55!'B;-2wQ55Q7YO2S<1O!';?%3f1g033?S<2!s[-bQ1<f1O2S<3O2S<4Q1WQ<3Q<!s9$!'wR%!s<+!s~%!%J?&S<6Q6xQ<4Q<5!sJ3!&Jm-qO1S<7O2S<8O2Q6zQ<4O1!%kK@<3Q<3!%#e%!tg%9Q<1Q<8!&0+82wQ!&0+C!sJ$Q!&Mb72w!&Mb9<:Q55!ui$!&2Q$5O2Q7YQ<7Q7a!&L_$f0O4Q<6!#mL5!,,O%S<;O1S<<!#=X&xQ<;!s>%=!#B9t!#4i5!#UI[!#<A@sQ!%AnMUQ4RQ;{!#A8'!#C5_!$_]%!%FD'<>!tLG8\!tL+S<?!#MrH!yv'V!#M^'54O2S<@!$e&$Wf1Q2wQ<@!{w+!sQ%f1f!|'$A!$I8$8h!|:%!#dq4Sf0!}6&AO2S<Cp,1Sf?O3S<!~T%!#3>wi2_3Hx!#4G$_!{U&!'N3%O8!$1X2Q!#kd$!um%E!#`b+9!#K/2!#J|&Q!#Jw0<EO1g033fS<FQ2qQ:`!%|T%!#K-%O2O2e!#M-1:aO4!#MV4b!#MV=bO3S<G!#MV'<G!#MV5c!#MV$fQ:z!#aN%!#a6'!#a9-;L!'0m,<H!#Ma0!#}2,2S<I!uh3cQ1!%n#$!ub%!#|{'XO2O1S<J!uj-!w6$!#az$VQ!#ar/!t-,K!tK-!t;5!v}$;KO!+\\'!#Nx&<L!#Nx|1!#[H,;Y!#b]3M!#b]6O3S<M!#4<'!#ZYD!%w$D!#YzO!#3h9;S!#Z<I5IO3S<N!#Z?0<O!%Ly&!#ZAL!v^,!z-%;_O2S<PQ;aQ;b!yw,;c!|t,c!x}/Q!#Vh$<R!%K^9!#Yv1!%wm/!#YmD6S<S!u0$!#P&{<IQ<L!#CS~!#CSX!#US$!%Bf'S<T!#CV;<I!%BN~Q!#P$,;K!#G:'!#fP~!#fP%!#ea,!}UE!#dQq<O!#cqe;`!|T&<R!#byLQ!#bF~Q3mQ!#M%,!&=@'!#M--!~:-U!#M34Q!#M-8!s95!#M8~!#M8`!|c+!|`=U!#M8~O4S<V!#M8+;L!#M81;LQ2x!wb+1S<W!#CL$!+B\$1Q!#M='!#xf4c!w~%X!#Kb%Y!#Li+<XQ<WO2S<ZO2S<!%=M%!sG2!xh-\!#DJ$]Q6xQ<YQ<[!sR4!#L:,!'$+'<^O2S<_!#Mc%Y!#McH<9Q<ZQ<_!#MX_<:!uX$X!#NY&XO2Q<WQ<^!&VfQ!{-7S<`!#Mj-]Q<<Q!#M;y!s%%!#?~,!%ky/R!#t$1;[O4S<a!#M^v!#zq+;O3S<b!#MlS!sg%<b!#@7%c!#Mz5!#}>U!&#h%:!t6$_!%|t$<d!te'!#~@_;!#~@/!#C-B!#OCI!vd'<dO!%h{0S<e!#9SSU!y;0!#Od+f!~J$f!#Oc0f!~+/gO2O2Q!#vN'5Q1!/#p%1`!#vH$Q1Wf4Q8iO!%h+1S<h!#:L?U!&L{&43O!%|?-<C!#4H'f?p+03mp+03oO7S<i!uZ$!#6Ww!s+$!#PJ8;fQ!#vI'VQ!#v'/!vE,j!#LHEiO1Q!#MI/!#P53d!#P56e!#P5=eO3S<k!#P5+k!#P55f!#P5$iQ:y!#ve/<K!#He+K!&|>$<l!#P+1!#=n&!sC$!#Rn9!#No6n!#No~Q!#5>0!#N>~!#N>N!#HbE<!'Mc&S<o!#NkI7>O3S<p!#vn3!#NhZ!#N]4<Q!#N]/!xY$q!#vv2!#ER=Q!#M}~Q9AQ<mQ<n!#D@~!#D@^!#8E+!#D@;m!#Mz~!#Mz-<!#Mz,!#Mw~!$<+O!$;eD!#MR-o!$:UZ;TQ!$:>,Q;V!#7D+!$:BBQ!$9v~!#RI~!#RI~!#RIG!#4qE<NQ5I!$+^2!#R~m!#4g$<Q!x],!#y'0!#S;~!#S;E!#Nl-<H!#Nl1<HQ!#N_;<\!#NG%r!#MR,\!#NG%sO2S<!'F<%!sG2!{\-O2S<uQ6xQ<rQ<t!sO3!#N/$v!#N/%r!#N/LsQ<v!#N/c\Q<\!#N/&\!#N/'!#MD0u!#MD~!#MD2!#Lzx<c!#LlZc!|E$!#Li4!#Isi<g!#Ij0g!yO1Q!#I3BQ!#H[~!#H[=!#r#-<j!#@G+h!#@G%w!#HV-!#F/9j!#o6+U!um-!#qw?g!#Hh6h!#Hh=hO3S<x!#Hh+x!#Hh5i!#Hh$mQ:x!#Hh0l!#Hh-:jO2S<y!#Hh1U!s>&z!uZ9l!#Hc5{!#Hc~!#Hc~!#Hc~@Q<p!#Hc'|!#HcI!$@[%!wG$}O3S<~!#Hn~q!#Hn-!tC$=0!#Hn~!#HnSzQ<{!#om~!#omY>!xL$}!#HnCz!#Hn~!#Hn/l!#Hn~!#Hn~!#Hn'|!#HnmU!#Hi~!#Hi~!#Hi~!#Hi~!#Hi2p!#Hi~!#Hi'q!#Hi~!#Hii!$/M%UO2S=1!#Ht1=1Q!#pU><!+mb%=2!#I#$=3!#H5+=2!#I#$=4O2S=!$>x%!sG2!#I#0=6Q6xQ=3Q=5!sO3<^O2S=7!#I#$=3!#I#K=4Q=7!#I#b=2Q=2!#I#%=2!#I#8=6!#I#~!#I#~!#I#+!#n:'7>O3S=8!#I5Y=8!#I5~!z6%f!z6&9!#I@/=9!#I@~!#I@zw!#I@-!#@q$:!#I@-!#Fd9w!#I@':j!#9F$!#I;?k!#I;6l!#I;=lO3S=;!#I;'=;!#I;5m!#I;$pQ:w!#I;0yO2Q;N!#I$'!%7m$2S=<!uB9y!#I$4==!#I$~!#I$~!#I$~@Q<~!#I$&=>Q;^!#H=p=0O2Q;d!#H&~!#H&M=<Q==!#H&~!#H&X<}Q7@Q8<!#H&B=<!#H&~!#H&/y!#H&~!#H&~!#H&&=>!#H&l:j!#H&~!#H&~!#H&~!#H&~!#H&2~!#H&~!#H&&=0!#H&~!#H&o!#=k$?!#H&2?!#H&B!s^%@!#H&%A!#G8,@!#H&%BO2S=C!#H&%!sG1!#H&1DQ6xQ=AQ=C!sO3!#H&$E!#H&%A!#H&LBQ=E!#H&c@Q=@!#H&&@!#H&9D!#H&~!#H&~!#H&5<}O3S=F!#H&ZF!#H&~!#H&&!z6%G!#H&0G!#H&~!#H&y=:O2Q;!'iu%!#ES9=:!#j1+e!#93$!#Go?n!#Go6o!#Go=oO3S=H!#Go+H!#Go5p!#Go$rQ:v!$[L&?Q;@!#Gg'5:!&qX$=!$5u85;O1S=J!%'7,=K!%'7~!%'7l:8!$>3D;AQ;D!%%^O:!vW%;BQ;EO!%%71!%FY1!'oD-!#FBvIQ=K!#FB~!#FBX92Q7@Q90!#FBC!$X2~!$X2/!+%<$!%NS~!%NS}!#7C$93!$}\$=LQ!$}\\!%Wk&9<!$}\@!w3%!#@Py!$y?-;!$y?2;!$y?$=MO2O2fS!#@E-5;!#@:%N!#?H%=MO2S=O!#7#%N!#?^+5;!$y,+=PQ6xQ=NQ=O!sJ3<7O2S=Q!#@&%N!#@&LMQ=Q!#@&b5;!tu$!$x9$;!$x98=P!#@&}!$wb~!$wb+93!#?sS=L!#?h4!$Np`!$x[+!#@VHQ!#@D0f0!%V#$=R!#@C0R!$w2/!$w%&96O!'-@9Q<C!'-?+?!%\n~!s+$!#@P;;I!|?$!$L{9H!#@@'6R!+%1%!#@@=6S!#@@6q!#@@=qO3S=S!#@@+S!#@@5r!#@@$u!&2M%1VQ!%o]$!%Dg%2L!%Dg2!%pw$2S=T!uK88IO1S=UQ3j!#@Q'V!#@Q~!#@QR!%DCD;3!#8sF!%CU'!v'%W!%CUW!%CJ$;5!{c&1!w5/!{=/Q!%C$~Q9AQ=TQ=V!#@m~!#@mX4SQ7@Q=W!#@mCT!#@m~!#@m-8IQ3jQ!%sV~!%sV~!zx$8e!$a/$=XQ!%?Ke4!%RM+!#@m6!%?K~!$qC03!$;P%!$ZN'eO2S=Y!$q9K!+]Y$75!$q/~!$q/`!#hyEYf!+z2~4!#D}+8I!#D}18IQ6oO2S=ZO!%?>+!#E$+8I!#E$%[!#E$&ZO2S=\!#E$%[!#D\+8I!'c>%O2S=]Q6xQ=[Q=\!sJ4!#Cw,eO1S=^O2S=!$pJ%=[!#E8LZQ=!$pJc8I!~w$v!|m$IO2Q6oQ=^Q76!#E8-]!#E8~!#E8~!#E8'8e!#E8TX!#]z5!%<V[3qO2S=`!#DJ0`!yF+Q!%<;6Q!%;|~!s+$!#]V>!&$[-!#B&1!#Aw9;!#]^+2L!#Fu$!#]^?s!#DD6t!#DD=tO3S=a!#DD+a!#DD5ue!&Hr5O4O4g034F!s~/!&C3$!t%$O2S=bQ:ZQ2JQ=bQ:\!s/'^!s/'b!s/'e!s/'h!s/'l!s/'o!s/'q!s/'tQ2OQ=b!'Gk9=cO4S=deQ=dg035Up,2fxQ1mg036gQ:!|&%[Q9SQ9SO2!&>S$9S!,&Q&d!&>f&9SQ6HQ2OQ9!&>_%Q!&>{%!,Qb1!1HQ4!s/$!1Ig'=eO!'=J5!ss4!sy/!s2'=eO1S=fO1S=g!st'h!sj>!sd$!sH@!tu1!s|'!syC!uZ/!t]%i!s_J!t8+!sWE!ut22Q!1M;6!s\&2A!v^=!st8]O1S=!/LQ$1S=!+]]$=l!s,%m!tcC!sHC!sN+lO!t{7!tr<1Q=kO1S=!,ha3!vk7!uJ-!sW%S=o!t;H!sME!z31!s_,jO1S=pO1S=q!sc%S=!1VB1!v+@!sRC1!tH41Q!t8'!t5E!yB1!tA&p!sd7!yL,9!{E?!1Rz2!uR?!s+%27O1S=s!t<:!}'<!sWK1!s24!s/-!1Q9$!s$=!xVN59!sk[!uO/!s+%!sq<!su%OQ1S!#7\8!s$AQ2Og0380O1O5S=tQ2c!s%~!s%~!s%~!s%{6EO1S=u!xF?!s$~!s$~!s$AS=vQ2JQ2HQ2R!s/&4V!s/-OQ2H!{0'S=w!|8$?Q9SO1Q7NQ9S!+rf$!s<5C!s<8F!s<8H!%R}$!s<&!|F,S=xQ9UQ:TQ=cp+03!,G7%!&Y1hb!s6,!&Y1&!/k&%!s;%!&:M&!~';S=yQ5f!&Y2$Q23!,oc%cQ25g039;Q6?Q29O1S=zQ!#BV+d!t-%9S!sE$A!s4+9O!sK,3i!s=+5lQ3j!s40k!s40l!s40o!t',5!s/'A!s/4!,BO%!s4TNQ6FQ6?Q:jO1O2S={!tH,5s!tV/5t!s[,A!s=-v!sK0w!s40x!v$,Q!s=-z!sK0{!s40|!s40}!s40~!s4/60!s401!s40!#G=/63O1!#G/-!s$_S=|Q2Jg03:JS=}g03;VS=~!&Yf%3j!,GC&1Q!/\l%>0O1!'aT$=}Q=~Q!,K$'6V!s=0OQ:jQ2!#Zc%6C!sB0!,K1&!wr+1eO1O2!sf21U!sf'g03<bS>1Q6C!#N,$!ss7={!sf3!#\$%!tS'!sf%56!sf:!t[,U!t[7X!sn21K!,rV$>2!svAV!sE%OQ=}!#M59>3Q=uQ!&h`$!&jU'!&jD'!&j3'!&iz'!&ii'!&iX'!&iG':RQ!&iP12d!#>l%9Y!x,%4!t{%!sJ0!uO'!sB7h!s=83i!s=9j!s=9k!s=9l!s=9o!s=9p!s=85K!s=9m!s=9n!s=9!tA95!tA:q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!zB962!s=93!s=%!&q`4!s$c!t8$YQ6M!s/'S!s/'!}$%YQ:a!s/'d!s/'g!s/'k!s/'n!se3:sQ2OQ:Y!~g3S>5!tG,!#ZJ$:YO2S>6Q!&iz$!sk%6M!u{%!s=3P!s=6M!s=&OQ>6!t='Q>5!t/&!s%%9SQ1SO2S>7Q3tO2S>8Q9!s6$9Q4^Q!s4$!s/$7Q3tQ4^!sV%!,[E$O4!$:`$6H!tJ&!sYD4!sY+F!sYHAQ5:!sY+C!t4K1O4!#zv$6;!ut&9!w3-9S>:Q9?Q3vQ4[g03>0S>;Q4G!'~>$2S><!s}$!s9+Q!sU$O4S>=O2Q1HQ><g03??Q1mQ=tQ=vQ4VQ=wQ=xg03@FQ23!#D5%!&#7$=yO2Q=cO5Q!+#I&8Q>=O3dQ4Wg03AXS>>Q16f0O1Q16f1O1Q1!'xb$6f2O1f1f0!+cP'4bf3!-Sc$b!1wh$O3S>?!#dz$!sI,!'a&$!s/$0O2!sc&6f3O1!sA$!-37%S>@Q>?!sB&4O1!t$$!sB&g03B6!-Oh%3f0n20!#bW&12!s-%0i2`2b!#d~$`i2a2b!,>6$!-\,$NS>AQ!uM4>@pB112`!s+$a!s+$NS>Bf0Q1<Q24Q1PQ23O1S>C!+q%&3O!+,O&4b!sK%!uO$Q1<Q>CO2O3dO4i2b1!#g0$bf4f3!u+&L!-7m,Vg03BZS>D!&zx%f!&zxtc!s6,!#Hm&c!#Hm3!sK$!#Hm8!&zx0>Eg03CeQ>:O1S>F!xo%VQ2G!#hW%!2$C$3Dog03F=Q9Ug03GKO2Q>FO2O2Q2RO3S>!sT$1=Q1I!y$%S>H!++8%!07E5!vD%HTS>!+jv&dQ>EQ>:O4!-;B4!09X%3!09X%!s@&f0!+$u%!u5$I^!u5&JO2O1g03JfS>KQ>E!s_$g03L3!sG&LO3!sn$!#jV$!#kj%2O!-A--VQ!x'+g!x'ud!x'5d!x'4d!x'LMQ!wy0!wN+!wE+i!wE8Q!w@+eQ>M!w@:g!w@&e!w@:MQ!w6%Q>KQ>M!ss&!w#9!-@vIi!t@&g!si$S>N!-@yZh!-@y'f!-@yTk!{#%OO!-@|O!yP1i!yPuf!yP5f!yP4f!yPLP!yP=!uq3!yG0gQ>P!yG/>N!y05P!y0/P!s\&!y03!vN0j!vNug!vN5g!vN4g!vNLQQ>Ff1!vN5!yM+l!|xBhQ>Q!|x:!0Bo%3h!|x11!vn'Q!vn/Q!ss&!vn1!|pJm!t8&k!|p&R!|p[l!|p+j!|pUo!|p%S!|pP!yB+l!yBui!yB5i!yB4i!yBJQ>Ff3!y?51If6f1O2Q!un3!y<0k!u[&m!u[uj!u[5j!u[4j!{wLT!~d0R!zt+4!zt'T!zt/!t'$k!zt5!vB47!$'O$Ip+040!|aBl!vK&n!vKuk!s6+7X!v?0k!v?LU!~L:!0Ia%3l!~L15!vV'U!vV/U!sP%!vV0!~JI41!t6&o!~J&V!~JZ40!~J+n!~JT43!x25!~GB!y#29!y#-2!y#Bo!y#%41!y#un!y#,m!y#0n!y#LW!|@0V!xh+8!xh'W!xh/W!uG%!xh2!uc,4!'I9%42!ucuo!#314o!#313o!uoLX!{p942!z`%40!{p19!v-'X!v-/X!sP%!v--!{nJ5!t4&!s]%S>Y!{n[4!{n'42!{nU7!{nT!xW+2!xW&4!xWt41!xW441!xW341!xWJ!{E0Y!x=+<Q!+Sd,45!u;u2!u;52!u;42!zlLZ!z4/Z!yP%!z40!yw3!0Ii%4!0Ii$S>[!uq+=Q1P!#uB$>\g03M<S>]Q!s%=!sk%;og03NDS>^Q3pQ2w!&'T-!$vd,3!t&$!'2h54!&%q$>_!&Ou%Q>^!#o=,OAS>`!vG,!&83$>a!,iG%>2O2S>b!t/&;oQ!tS7U!tN0>_!te-!t;/Q>`Q!t#+56O2S>c!t#@!%0k$!t#0U!sz?3qO2S>d!t{Ae!sz3!$wl$!sz0a!sH$=J!sg&!uE+S>eO3Q=U!s>$jQ>0O2S>f!xx+S>g!$I5+!{\%!xi2!{\+6!{\u3!s6+>a!{P03!{PLhQ=z!{P+!x}$4Q>3!{P>7!{P&5!{P&i!ue+>Q>\Q!{CD5!wl64!{>3S>j!{A<4!w]%k!'%\$>l!y34!{?+4!{?%mQ!{4%S>n!y:84!{7+S>o!y=,k!{:/S>p!zA3mQ!{2%S>q!s}<!{5%S>r!s}0!{8$S>s!sx6!{0$S>t!tw=!,6:$>u!sx/!{6%S>v!sx0mO2S>w!{<&!{+'!zy,!#9}$ef0O1Q>g!0b&%>!-?X$!xc3!/V5%46!#=<0?!x`H6!uA65!#4x5!tX%!x995!x9%xQ!#4G=5!#4G4!yT55!yT%y!#4_>xQ!#4T=5!#4T5y!#4T9xQ!#4I=5!#4I5y!#4I6x!#4I'!x370124f0Q>kQ8oQ>k!/wT$!#48$!}QN!|}$>kO1Q!|3+oO3Q>pQ!{D+rO3Q>sQ!zZ+uO3Q>vQ!yx>Q>AQ!#k6':Q>!%z4&29!#k-2:!#k-+\O!#k-$!#k%$!#Iz&J!sM$9Q1NQ1O!s2%O2dO3Q>\O!-$c$=Q>\!sQ$!zz3!0]:%48!zz1Af0!v0@!zy$8!w~67!#<s:!z#17!z#%z!{:=!2p[$>{!{:?7!#<[5z!zz?{!zz?7!zz6z!zz:{!zz?7!zz6z!zz7{!zz>i2c1b!{#$cf1Q2:f0!zy+!x,-9!x,&7!x,1@!yh$!x-C7!u266!x-I6!x-%|!x-=!2~b$>}!x-?6!x-6|!x-?}!x-?6!x-6|!x-:}!x-?6!x-6|!x-7}!x->!so$!#MWR9p+048!yZ%<g03O^S>~!-gI]p+04:!t#,!uY,8!xU/S?0Q55f0!&{~44!$Nn$2S?1O!'jI,?!s;$!$yO~!$yO3!$c|?;sQ6kQ!'=r'!%:HEHQ1SQ<@Q<@O!-V5%!'<K$!,p8xS?!%;/$AOC!y$S:!}b&9!zf,?0O2O3g03Q8S?!y~$8!s:%<g03RZS?4!yHb;!tB&:!|&69!yO15O2O3S?6Q!tW%9Q?5O2S?7!#3959!sX%8Q1U!#3//9O1O1Q>bO2S?9Q?9!zF89!zF':O1S?;!zI-:!s>%<!$lPw!+5A,!%YjE!%TVI;RQ6k!%$_+7>!%Jq+!$khOHQ!-B^$UO3S?=!{:&2w!'%$%?>!%$k$1UO!#YL0!%0}+!w^%HO!&t8/4DO!+?9~?;Q!wrw!$}UT!%%9@!&_Y,6j!$}P$??!wl&S?@!%gqe!&N=,!sS@>Q4RQ!tJ+!%HWI!,\<&0!#M$&?AQ1VQ4!-`K$UQ8BO!%-k1!&zA-p+04BO!%Hj~!'7\%nQ?9Q1KQ4sO1S?!tb$!{,&!sA%>dO2S?CQ?CO3eOG!#6:R;Q>]Q?6Q1PQ?8!#=Q0?9!#6B%SoS?DQ?7g03UUS?EQ1Sg03VmS?FQ?!#E6$g03XRS?GQ?9O1O4O2O<Q!#=+c<!#Be+;!#6e5:!#6e0H!#Bh<:!#A`7!#6\':!#6\,I!#7S$JQ?D!#7V%:Q?HO2S?KQ!up$Q?FQ?K!uk$Q?GQ?I!uf%S?L!th2UO2S?M!#>s::!#7S&N!#>s/NO1O2Q!#;Q\!vQ$?J!#;O,M!v5$?3Q?L!s3%<Q!#;Cc=!#GI/<!wb6;!wb1O!wb=!'>Z$?P!we=!/Y4$?Q!wh&R!#Eh9;!w;+S!x2%T!ul$!x5';Q?OO2S?U!x5-U!x5,R!x5%Q?SO2S?VQ2wQ?P!u9/WQ:jQ>`Q?QQ>cO2S?XQ?X!xI8;!xI'YO1S?Z!xL-Y!s>%[!#<v~!#<vp<N!#<v/<}!#<vX!#<i,Q?>!vu,!'Zi%j!#<mAJ!#<m1F!#<m~Q?ZQ!wiw!#<mT!#<2g!&AY,!xW@}!#<2U?!&&0,:!/{K%:j!#<$ED!#<$~!#<$+!}e%4uO2Q!#<$3X!#<$%\Q?\!#<$W=Q>]Q?TQ1PQ?W!#<$1X!#6s$DQ?V!#3u,VO1Q:jQ?GQ?X!#;ll>!#WY2=!#5s5<!#760]!#76<<!sH%^!#76<<!#76$_!#76%`!#769<!#76'a!t<-?^!#Wb=?_!#6Z%b!#7h$c!#7e$!#7k+<Q?]O2S?d!vt-d!#7k+`!#7k&aO2S?e!sK-e!wA,b!#=G&f!tz1:jO2S?g!#=G:<!#7|&!/v&/?h!#=Ga!x+$?c!#=G,g!#=G'f!s3%!#=Ge?!#]p5>!wz6=!y=1i!y===!sH%j!y===!y=%k!y=&l!y=:=!y=+m!y=/j!y=?k!y=&n!sz>!x=%o!y_%p!y\+!yb,=Q?iO2S?q!y=-q!yb,l!yb'mO2S?r!sK-r!yb,n!sK'oO2S?s!u0'!uE$tQ1e!t|'dO2S?uQ?u!yq8=!yq'vO1S?w!yt-v!s>%x!#>o~!#>oqp!#>o/8<!#>ohU!#>j&1e!#>jAL!#>j1H!#>j~Q?wQ!wdw!#>j~!#>j=!%NF,!%G#?<!#>ja1e!#>j$1e!#>jEF!#>j~!#>j0kQ?B!#>j6u!}x&yQ?y!#>jW?Q>]Q?pQ1PQ?t!#>j1u!#>j's!#3k,sO1Q1eQ?GQ?u!#>jl@Q!#oK7?!#6B5>!#8Y0z!#8Y<>!sH%{!#8Y<>!#8Y$|!#8Y%}!#7]9>!#8Y'~!#8Y-{!#8Y>|!#8Y$@0!sz>:jO2S@1!sz2U!su:dO2S@2O2O3S@!#9'/!#91+>Q?zO2S@4!ww,@4!#91+}!#8d&~O2S@5!sK-5!#91'@0!sK&@1O2S@6!sK-6!xi+@2!#@:%@7!vD2eO2S@8!#@::!0Gj&@9!#@:-@9!#@:a!yT$@!w+-@8!#@:&@7!s3%!#@:eA!zb5!ze&@!xN6?!ze0@:!ze=?!sH%;!ze=?!ze$@<!ze%@=!yi:?!ze'@>!t<-@;!ze>@<!ze&?!sz>!ze%@!sz2U!su:!ze$A!tq?!y:$B!{/%C!{+2!{2,?Q@:O2S@D!z@-D!{2+@=!ze'>O2S@E!sK-E!{2,?!sK'@O2S@F!sK-F!{2,A!sK'BO2S@G!uV&!uk%HQ3fQ@<Q@<!{68?!{6'IO1S@J!{9-I!s>%K!#AW~!#AWq~!#AW/5J!#AWg:j!#AW&3f!#AWAN!#AW1J!#AW~Q@JQ!wdw!#AW~!#AW=!/ye,!%iL?J!#AWa3f!#AW$3f!#AWEH!#AW~!#AW+@<!#AO3!#46'LQ@L!#AOWAQ>]Q@CQ1PQ@H!#5>0@<!#AO&@G!#3X,GO1Q3fQ?GQ@<!#AO&g03Y!0MISp,2H!tR$B!#9g7!#9j%A!#6\5@!#9j0M!#9j<!0'P$@N!#9j<@!#9j$O!#9j%P!#7w9@!#9j'Q!#8n-N!#9j>O!#9j%R!sz>!#6}$S!sz2U!su:!xZ$T!tq?eO2S@U!su1!$234@O!#:4$V!#:14!#:7+@Q@MO2S@W!xk-W!#:7+P!#9E&QO2S@X!sK-X!#:7+!#lD&@SO2S@Y!sK-Y!#:7+T!sK'!v~$Z!sK-Z!z&,O!#Bh&[!w9'Q5;!#:K7!0Rs&@\O1S@]!#:K,!-is$@^!$23~!$23P93Q6k!+ij+!$23J=RQ=R!$23+!$P8'!-{J~Q@]Q!vYt!%zZB!&8A:T!#8NAIQ4R!&/Y-!%zv;!'[W%!0'>+!%pT$!%{3~OB!#7KKg03[?S@_!#5|'@V!$<x&g03\OS@`Q@[g03]nS@aQ1hQ@[O!$@j0<g03_O!#7B[C!#7B:!#7E%B!#475A!#7E0b!#7E<A!sH%c!#7E<A!#7E$d!#7E%e!#5R9A!#7E'f!#5R-c!#7E>d!#7E%g!sz>!#7E$h!sz2U!su:dO2S@i!tq?eO2S@j!su1!#7E5d!sH$!xX&S@kQ@`!#7P>AQ@!v<$l!#69,l!#7P+e!#6^&fO2S@m!sK-m!#7P+g!sK'hO2S@n!sK-n!#7P+i!sK'!v5$o!sK-o!#7P+d!#7P&pQ!zR&p!zR1S@qQ>0Q8I!#7e7A!#7e&rO!#SB-rO!$Bl~!$BlS8eQ6k!,,g+!#7_K`Q=`!$Bl~!$Bl&!s+$AOA!#D>L!#3l$!~N$@k!$I^&g03`gS@sQ!wy$!#3U%bHS@t!$q&FG!$Nw%E!$Nw$!$q#YF!$q#'D!$q#TI!$q#NfLQ@t!uF>!2+\%4D!$Q?0MQ!4F4'!uWX!2+m'4!2+m'!4F2:M!0`|0fMQ!4Ey'!s>3@O2S@uQ2B!sA5EO2S@v!s\%!vT/1IfO!$|V,!2,pG!#8n=!#8q%C!#5c5B!#8q0w!#8q<B!sH%x!#8q<B!#8q$y!#8q%z!#6~9B!#8q'{!#6~-x!#8q>y!#8q%|!sz>!#8q$}!sz2U!su:dO2S@~!tq?eO2SA0!su1!#8q5y!#8q-!}e'SA1Q9A!zw5!35~%4C!zw1LQ2:QA1!zx]D!sd$<!wL'<SA2!z|?LO5SA!zL1L!-Na$A4!-Na$A5!sD3@O2SA6!{,$SA7!sD3EO2SA8!sb&9!{33N!{3-!37N5SA:O2SA;O2SA<O2SA=O2SA>O2f;Q9AQA2QA>g03bb!v2U@s!#=IABQ@wO2SA?!#<2+A?!#=I+zO1SA@!#<Z${O2SAA!sN-A!#=L+|O1SAB!sN%}O2SAC!sN-C!#=O+~O1SAD!sN$A0O2SA!#b#,AE!#=R+yO1SAFO4O2SAG!#=U%AG!#=U0!$uX$AH!xg,f0!/V]&U!#;1&C!uyEC!&<$$!#>W-AI!te-I!v,+!~L/C!~L$AJ!$_Y$1SAK!uL$!sq%!$qy$AL!sl-L!vK+>`QAJ!$_B$1SAM!s],!$_6$SAN!s]-N!vZ+!s]&d!s]%O!t<-!$K<$AP!s]-P!vi+AJO1SAQ!vi%R!vi'R!vi6!vHIQ!'^L-SASO2!tE+!v5&Q1UQ!v+%SATQ2wQ:!$'J,SAU!sX-QAT!v5%!u}%SAV!t0$e!sV/W!sV0V!v-%!uv%SAXQ2wQ3!+,a-AY!sV0X!v#%!uw%!ut%!tu+!uv2!$o%&g03d6SAZQ1C!y\$!yYFBQASO2SA[!v&0!#88$QA@O4SA\O2SA]!v_'UO2SA^O2SA_!sY&A\!u~$BO4SA`O2SAa!sR&:jO2SAbO2SAc!sR'`!uz$DO4SAdO2SAe!s~'eO2SAfO2SAg!sR'd!uv$FO4SAhO2SAi!u|,!#;D0AjO2!u^9A]QA!u$$kQ!tj%lQAWO2SAmQ!tN%nQAYO2SAoQ!t2%pQ!ss$>0Q>0Q!vh$g03dTSAq!vm$`QAiQ!sK$!s%$!w0$2tQ1CQ?DQAgQ!sn$!s%$!wK-?3QAeQAnQAfQAY!s\4cQ!t\$!s%$!s\2aQAlQAbQAW!s\4_Q!uJ$!s%$!s\2]!s%$^QA!03`$CQA]O!'LJ&AUO2O:Q3vQ2t!v1$!s3%1S!v6$!s@,d!s@/Y!s@/h!s3'Aq!vJ$!sM+!zH$:!#4jD!z&-QA[!z$,O2Q!yo%!$3p,A!$3p%!#7H%!yc%!$#K,A!$#K%!#7@&!yW$t!sF-t!|T&!#78%u!#3M&u!#3MKAk!su-]!t]/SAvQ!~C2v!t]/SAwQ!~32w!t]/!z%'O2O3e!#@O+p+04>O6!vg&!#8t-O3eO?Q9AQA3QA=g03f2!#>e7p+04EfLQ!4b}+PO3SAxp+04@fDQ4WO:!sm$5QA<!$xG%!#=z$E!#G4%!#qQ$=f0Q1R!#3d%cSAyp+04?QA4fDQ2>!y#$HQ2IQ2>QAx!#FS%6!t#$7QA;g03gGSAzQ1=QA6Q!%1=-E!%1=tB!s6+@y!%1=/B!%1=JA{g03geSA|Q=|Q2@!uE$1Q1PQ2AO1SA}fHQ2@O!-oH$=QA}!ud$!#Aa$A6QA}!$|3'A}!v`/2B!v`'!$}b-A}Q2B!$}b&A!$}b1A}!$}b'2BO!$}b/@uf0O6i2d1!&QW$d!w6$9QA:Q!w1&!%FE&A{Q!uA&E!uA'RfHQ2E!u9+1RO2SA~O6QA9!xu'RQAyQA~Q@vf0O!#T8$d!#DD$fFf1g03hof1QAxQ2QQ4Wf0O5O2i2e2Hr!uZ$e!s+$0!&Pi2i2f4HDI!#aJ$fi2g4HDI!#Te$g!s:%!s2Si2h3Hms!s3$!1Cf$b!s2%i2i4__rc!s4$i!t]$hi2j4Hinv!s4$j!+rW$n211100001012!s/$0!%9;$bi2k3Hf!uF%k!sSEl2H!4iO$l!sRC!#S&%!sL&0!sL-123000i2m1!'@D$mi2n4Hsok!s4$ni2o3Hf!uW%oi2p3Hv!s3%pi2q5Hpin!v#%qi2r4Hsc!vx%ri2s4Hsc!w<%si2t3A5!xA%ti2u3A!1G-%ui2v3A!1F2%vi2w3Z9!s@%wi2x3C!sM&xi2y3C4!st%yi2z4C17!#w^$zi2{3P2!u]%{i2|2P9!s2$|!uc+0!v];}2P!#Rg$}!v77!sR1~2P!#[W$~!sR?212bi303FRIpB2130i313Pz!yU$31i323Pza!s3$2i333Pin!s3$3i345Pstrm!s5$4i352PS!s2$5i363MO!s?%6i371T!s1$7i383MZ!s>%8!s9'93_H!uu$39i3:3HG!y5$3:i3;3_H!u7$3;!ucD3<3_H7!sS$<!sSE=3_H6!sS$=!sSE>3_H5!sS$>!sSC!x-D3?3_H4!ss$?!sSE@3_H3!sS$@!sSEA3_H!y1$3A!sSEB3_H1!sS$B!uwEC3_H!s3$3C!sSED2_H!sR$D!z3EE3Hfl!xv$Ei3F3HIN!s`$Fi3G4HOUT!s4$G!uDEH5H!zG%013H!tqEI3HPB!sS$I!sSEJ3HHD!sS$J!sSEK3HPV!sS$K!sSEL2HW!sR$L!sREM2HS!sR$M!sREN3Hsp!sS$N!sS=i3O2RF!wB$Oi3P2Ch!s2$Pi3Q2Cp!s2$Qi3R2Cw!s2$Ri3S3Hol!s}$Si3T3Hao!s3$T!weEU4Eout!sT$U!sTEV3Ein!sS$V!ubEW2Lh!sR$W!sREX2L!v5%X!sREY2Lw!sR$Y!{+EZ2HC!sR$Z!s+$@i3[2MF!s2$[!t8C!sL$A!sLH!}_F\3HR!tY%\!sSC!wNC!sl$C!sLHD!xBE]2Zs!sR$]!sxHP!v/HQ!sLHR!x/C!v{%i3^2MP!s2$^!w/E_2M!}E%_!tRH!#65E`3Hp!sS%`!syHD!syEa3Har!sS$a!sSEb3Hsc!sS$!y1+1!{X<c4El!0Oa$3ci3d3Eh!s3%d!xxEe3Ew!sS%e!sS=i3f3HS!#;@$fi3g3HR!|j%g!t/Eh2H!#8&$h!u>+0!u>;i3Had!sS$ii3j4Hpb!#57$ji3k3Hs!tv%ki3l3Hp!#<I$li3m3P1!t<$3mi3n3HRG!s3$ni3o3HDI!s3$oi3p1Y!s1$p!tg$Mi3q2m!#<`$qi3r4reg!t,%ro").
Qed.

End Walk.
End FXG.
