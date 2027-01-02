(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the mid part's blocks
   +0x484 -> +0x608: have = window_size - strstart, the slide when have < avail_in and block_start >= w_size
   (block_start / strstart -= w_size, memcpy(window, window + w_size, strstart), matches, have += w_size, insert),
   have = MIN(have, avail_in), and read_buf(strm, window + strstart, have) INLINED (avail_in -= have, memcpy into the
   window, adler32 when wrap == 1, adler, next_in / total_in += have), strstart += have, insert += ..., high_water.
   One lemma per straight-line block, as D6U/DeflStored6u_6 (whose read_buf is a call). Kit from DeflStored6p_1
   (                  ). NEW.
              (          , zlib 1.4): the blocks build on the 1.4 code as they are, but the last one: m5_blk also loads
   flush into a6 (SP+24) for the final part, so it takes the frame (FRM). *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2b DeflStored6p_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6p_6 () := KReplay.lz_vm "#%,IC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6P9DeflKit6p2DI!sue>DeflStored6p_1?DSTORED_FRAME6p!t/t<!t/,!t+v5HREGS!xy25Logic2eq00C8!xq[PropExec4getrK!zMD!{b>1Z!{[/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z2le!u9@1!s`>t!sB<3addC!}=x9ds_w_size!tK=pow!y183and!}Q^!tf@:ds_matches!uo}insert!t-y;ds_strstart!z6_7BitsLib2BR!~Ua2DP5DPImg5psegs!#6PoFd!yT=mul!w$y>ds_lit_buf!z~$!uGoRZ!|}~indow!t-y7ds_prev!t+}head!t+}strm!t+y<ds_hash_size!#;09x00I!#;0Z6CatSim6msteps!#;ygmkst!{<e6Segs6p7s6p_rom!#>zr45e3_st!#Du;4bool00!#5Y^9!#<i$Tac6reg_inK!t;<list!#>e3!sF31K!t{A2!#7Vf6BR_ou!#8I_8DSLayout;dsl_scalars!swh:dsl_array!#<Ll9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!vP$ing_bufC!#CD7notK!#OcB2!vDf5cell!xyi8p!#<+%!u/<3na!~_?!sE$1!{Zl6ZIface7arr_len!s~xge!#3Kh6p!#>X$!srjhea!{_aZ!#53&z!#53q6p!#?,$!tkg9zsl_inpu!#<we<DeflBlkApi6p8zsl_outA!#F5n6RZmisc!syo3CST!uqr5rod!#Wjf!ts-GDo!#KG<sub!#5W75proj1!tVe:TreesRod6pAtrees_rod_clear!u]g!vZ0;got6p!t'%!uK=2!#47r3arr!#Hex8cs!|n&!x-;6of_natC!#:I;length!tmy:cs_out_!#Mi{<cs_avai!~k$!x@86eq_ind!|>o<region_facts!#5~g6zp!#Flc!sr'5zp_in!sq`!}H'@!#C#$!}G$apart!~Lp3!#eag!sw-9trod_ok6pI!#co<0I4!|8&9micromega:ZM!s1';!|M%!tY$!#lL=!#Lx$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#RR=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#ky72eq!#T4C1!t:A=!t:0C!zh<4find!v^E!w%F7!#[|8or!#X+`!#4['5tr_lo!sqlhi!sqh8tr_sde!#E+f<DeflSlow6_1p6wf_lbs!#4/?3!sD@!|nF5!u'p2p4hide!szr6hidd!#PJ]!#=v59dsh_flush!s|o8!#<;%i!|{6;ZifyClasses;rew_iff_rev!#@`2Peano2lt!siB5mkrelI!#Tt?0!#D`24Znat5Nat2Z6inj_lt!#6\H5!#E1;3fs!#Br,5Lists7ListDef3nth!#:2<prod!$$Df!#Is/3ZRFK!tAA1!uB=snd!#{i@;bv_unsigned!u0r5zrh_O!s{r6zrh_HD!s|wPV!uwwWC<!s{c!#kB063FXG4Walk7NZF_rng!#Rd<eqb!tM}6F4!tL$:!t/q1<ds6p!#~F'!#bid4cellC;!tt_2DP2Zd4DS6p;!tl$!$#'%!s{k=!s{$!#~x'!tzq!$'p%!#=`twsz!z9<8ltb_spec!#6,;8BoolSpec!#7{4!{#,ltb!#T1x;set!$,B~te:set!y>'!#Dr68!#U9$_rK!#9c96Forall02I!{j_!#vE$8sidecond!#F5`!st+c_deno!#UQ_!#x/+3mkE!#:a<app!t5i6NoVals!{or3dfF!yWy?ds_dyn_ltree_fc!t4~yn_d!t4'!xAiF0'K!zuo5!st_!$<u,4e!#S?$!tjo1K!$Ia?5Instr;branch_!uDv!tNU6!#<Ee<cell_read_a!#HCI!$@V<6modul!#l><9mod_small!$01d3rd!#bG_!$C[-ed!#|<C1!$Oo:?!s<26BvBase=bytes_le_to_ZK!#X^?!#a-/2!wKD5Psatz06!sOK4!#Ss=3Pol!$HHA3!t6K2!u\N1!#;uB1!#;#e9scs!#;$n=!tj%_of_rev!#^\73and01!~vp3!u3i7pins_okI!tjo0!#ZfD4!}[kvv!v#i8vb_go!#?%^!#<x2;LmatchModel8wb_range!t+yp!t+'!vsi3vf1!vtjf!vt'!zlirg!su$!#G[e6!#v0$00K!srm!#4Lf7flat_ok!sqf6sok_ok!#:AJ>Riscv!sE+8store!tXb!x%,>symex_!s{'I!#a}8e!#a;Ee!#bIA7!#c4%!sMB9and_morph!#O$8!#cv$fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#dtDapp!v@>9is_nonne!#[~<>pow_po!sND:pow!sJC6to_na!#<6i8!~;&!#32i;!z/&ou!$&If!#]]14dsCp!#3@e9sym!$if%!#>]p<!#5yfsentry!#5yh!sr&1I!vSp!#X?f3run!z1j!uZ$!ti%!$n|=N00!#k~@5bv_eq!#9Cfregs!#9Cj_reg!#=^jchang!$M>`!st-sr_pi!$Pj`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#Led!vF+_log!#T][7CatExec6wbytes!#SKRZ_to_le_!sc%!#8&c@!#8&+Call6p=DI_s!#ghd!#|`5<!t$%!#g`$!$/o9x01!#:Ns9HREGS_via!#h};tra!|Qh6s!$QXc!#:l,6szwrapC3!#6-$7tactics<f_equal_help!t9j<!t9%!#\x$!#QxD6!#o?<o!#iLj:!$cd$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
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
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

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
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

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

Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Local Abbreviation e3_st := DeflStored6p_4.e3_st.
Local Abbreviation e9_st := DeflStored6p_4.e9_st.
Local Abbreviation e5_ins := (DeflStored6p_4.e5_ins ds).
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* DeflStored6p_4's scalar-store forwarding; it stops when the kinds run out (the inner stores are forwarded by hand) *)
Ltac di_fwd6_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd6_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | DeflStored6p_4.S4Strstart => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4Insert => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4Matches => pose proof (DeflStoredCall6p.DI_st_matches ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4HighWater => pose proof (DeflStoredCall6p.DI_st_high_water ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      | _ => idtac
      end
  | _ => idtac
  end.
Ltac di_fwd6 M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd6_rec M ksr.
Local Ltac fwd6 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd6 M ks end.

(* the lw-loaded avail_in (sign-extended) against an unsigned 32-bit value h < 2^31 *)
Lemma sx_ge_u : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> (h <? a) = false -> szwrap 32 a mod 2 ^ 64 <= h.
Proof using HMB.
  intros h a Hh Ha E. apply Z.ltb_ge in E. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia.
Qed.
Lemma sx_lt_u : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> h < a -> h < szwrap 32 a mod 2 ^ 64.
Proof using HMB. intros h a Hh Ha E. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia. Qed.

Local Ltac m_side :=
  first [ apply sx_lt_u; lia
        | apply sx_ge_u; [lia | lia | apply Z.ltb_ge; lia]
        | match goal with |- szwrap 32 ?a mod _ < szwrap 32 ?b mod _ =>
            rewrite (szwrap_small 32 a) by lia; rewrite (Z.mod_small a) by lia; apply sx_lt_u; lia end
        | match goal with |- szwrap 32 ?b mod _ <= szwrap 32 ?a mod _ =>
            rewrite (szwrap_small 32 a) by lia; rewrite (Z.mod_small a) by lia; apply sx_ge_u; [lia | lia | apply Z.ltb_ge; lia] end
        | lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end
        | lazymatch goal with |- szwrap 32 ?a mod _ = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia end
        | rewrite ?Z.mod_small by lia; lia ].

(* ------------------------------------------------------------------ *)
(* +0x484: have = window_size - strstart; have < avail_in && block_start >= w_size ? the slide : +0x4f4 *)
(* ------------------------------------------------------------------ *)

Definition mhave (X : deflate_state) : Z := wrap32 (ds_window_size X - ds_strstart X).
Definition m1_slide (X : deflate_state) : bool := (mhave X <? cs_avail_in (ds_strm X)) && (ws <=? ds_block_start X).

Lemma m1_noslide : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  0 <= ds_strstart X <= ds_window_size X -> ds_window_size X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X < 2 ^ 63 -> m1_slide X = false ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (mhave X) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  assert (Emh : mhave X = ds_window_size X - ds_strstart X)
    by (unfold mhave; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slide in Hsl. rewrite Emh in Hsl |- *.
  revert Hsl. destruct (Z.ltb_spec (ds_window_size X - ds_strstart X) (cs_avail_in (ds_strm X))) as [T|T]; cbn [andb]; intros Hsl.
  - apply Z.leb_gt in Hsl.
    run 12%nat [false; true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1A" g end; fail ].
  - run 8%nat [true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37)]
      [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X)] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1B" g end; fail ].
Qed.

Lemma m1_slide_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  ds_block_start X < 2 ^ 63 -> m1_slide X = true ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_strstart (set_block_start X (ds_block_start X - ws)) (ds_strstart X - ws))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (mhave X) /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x53c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  assert (Emh : mhave X = ds_window_size X - ds_strstart X)
    by (unfold mhave; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slide in Hsl. rewrite Emh in Hsl |- *.
  apply andb_prop in Hsl. destruct Hsl as [Hs1 Hs2]. apply Z.ltb_lt in Hs1. apply Z.leb_le in Hs2.
  run 20%nat [false; false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63)]
    [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws; W] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1C" g; fail] end.
  clear_aparts. fwd6 [DeflStored6p_4.S4BlockStart; DeflStored6p_4.S4Strstart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-M1C" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4c8 (the slide's memcpy returned): matches < 2 ? matches++; have += w_size; strstart < insert ? insert := strstart *)
(* ------------------------------------------------------------------ *)

Lemma m2_blk : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> 0 <= h -> h + ws < 2 ^ 31 ->
  0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x53c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) M s6p_rom)
    /\ DI m1 M (e3_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (h + ws) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_6 ()) [] "#2w|p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1Cg005TS1Dg0062S1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg007AS1Fg008bS1Gf3f2f1O<g00:@S1H!s]%2spf5O3g00;WS1I!tj%<1S1Jf6g00=8S1KQ!ut$=[S1L!ub$1Q!u^%M!u+%Ng00>9S1Og00>US1PQ15Q1NO2dO3O2g00?8S1Qf2O1!t6$@BS1Rg00@^S1Sf3O2S1Tg00A<S1Ug00AXS1Vf4g00B5S1W!uF$O1!sn$CUS1XQ!tS&!w7&Y!s6$1!s%-!s?&ZO1S1[O1S1\O1S1]O2S1^!sm$D2S1_Q1RQ1Sg00DMS1`f6O1O2Q1UQ!s2%Q1^O2O2Q!sN-EnS1af7!sN+!s2$!sN6GNS1bf8!sN+!s2$!sN&f7Q!x%HQ1FQ1Gf;f:f9O<Q1_g00I0S1cg00J7S1d!u{'2!wV'!s+/!s%2!sM/!v:&eO1S1fO1S1gO1!s$,S1h!s5/!s9%i!t:7!s/%hO1S1j!sW3k!tk:!sO4lg00KD!uy=O6S1m!vF1g00LSS1ng00M0S1o!y4&!t@$!zQ$pO2S1qf;f:O;!vV%NUS1r!w:M<f;g00OdS1sf:O1g00QDS1t!s2&RbS1u!s2&T@S1vf:O1O?!xn$IQ1DQ1Wf:O1Q!zv,3!sB+g00U^S1w!sG%w!sG-!s`%o!s?%!uJ'O3O2O2!zo$WAS1xQ1>!s%$xQ!~w$!uS%W[S1yQ1dg00XdS1zp,2fxf@Q1KQ1<!wN-!x~5!s8/!|/${!w]'|O1S1}!ws1O1S1~Q1OO3S20f>g00YkS21O5Q!tB'1!tB4!zQ2!sx522!sx&3f0Q21O5S24!vN&!|3N?f0g00[<S25f=O1!|=$Q!#54-1O3S26!wM'=Q1J!t{&5Q1N!tP&7O2S28Q1QQ1Vf<!x,-2!x1/!sb1!#3}$4O1S29O1!so&:O2S2;!so$b!t]$!se$6Q15O1S2<Q1Ig00\SS2=g00]3S2>!u5$^@S2?Q2<!t&-2!t&&@!t&&Q!sG%2:Q!sP3f!sH27g00^`S2AQ2<!y^$!s$$S2B!yc$_@S2CO3S2D!uJ,3f1O2S2EQ1JfB!s2%FO3!#9~$i201rpB1120!zO%O2O2i211MpB0121O2i221R!s3$2O2f0Q1cQ1dQ1iQ1kQ1lQ!}z3Q1qf=f<!}V$Q!}QO?f>Q1sf=O1Q1t!s,%u!s,%v!w1$!}=1=!}=:Q1w!sB%!}87=!}87!tvS@f?Q1sf>!tv%!s,$u!s,%vf>!tv4>!tv>>!tv;>!tv5Q!#3%6Q!~|$!}[+DQ20fB!|z$Q!|zWCf0Q25fA!|u'!|e/!|M+@!|M=!|$+A!|$&2<Q!zF+!z=%Ff1O2!z:'!z53!z0'!z'/!w_NBfAQ1sf!|`$t!s,%u!s,%vf@!w_4A!w_>A!w_;A!w_7!s{-B!s{>B!s{;B!s{3!xZGHQ20fF!xZ]G!xZ%E!xZ@D!xZFE!xZ<J!xZS!vd'D!vd>E!vd;E!vd5!s]-F!s];F!s]1!wAGLQ20fJ!wA]K!wA%I!wA@H!wAFI!wA<N!wAYwfH!vF;I!vF1g00_`!#8VCKfJf=!#F`&`kS2G!sY/fK!sR'fJO8!sK%b<S2HQ1d!sB%fJO4!s>%cLS2IfJO1!s5%diS2J!sM'p!sM,f8S2K!tY+fK!vU$g00gES2L!sz%g00hOS2M!vp%2LfKg00i]S2Np,1pO1Q1qO3!#M>$k0S2O!uy$A!sw&0O1g00kIS2PQ1@O1S2QO3O1S2RQ!sP'fMf1O1Q!s?%!#<R&31x!wL$3!wL,!#3B&!v22L!v2+K!v2$Q!v,%!s=$fK!u^$Q2IfK!v$$Q!u{%L!sV&!sC%!uv-L!u[+!sf$Q!ul-LQ!ug3Q!u;/N!u;4!u65!|:GQQ20fO!|:]P!|:%N!|:@M!|:FN!|:<S!|:R!ww2N!ww+M!ww/O!ww$N!ww+N!ww/O!sV$N!ww5O!wf+O!ww3O!wwAQ!wwH!tl'P!tl$O!tl+O!tl/P!tl$O!tl5P!t[+P!tl3P!tlAR!tlD!ycGUQ20fS!yc]T!yc%R!yc@Q!ycFR!yc<W!ycS!wU$R!wU$Q!wU+R!wU/!ys%R!wU5S!wD+S!wU3S!wUAU!wUF!tW$S!tW/T!tW$S!tW5T!tF+T!tW3T!tWAV!tWB!y+GYQ20fW!y+]X!y+%V!y+@U!y+FV!y+<[!y+SIfU!w@/W!w@$V!w@5W!w/+W!w@3W!w@AY!w@D!tK'X!tK$W!tK5X!t:+X!tK3X!tKAZ!tK@!xcG]Q20f[!xc]\!xc%Z!xc@Y!xcFZ!xc<_!xcS!w4$Z!w4$Y!w45[!v{+[!w43[!w4A]!w4B!t61\!s}+\!t63\!t6A^!t6>!xBGaQ20f_!xB]`!xB%^!xB@]!xBF^!xB<c!xBS!vw-^!vf+_!vw3_!vwAa!vw@!sh$`!sy3`!syAb!sy<!wpGeQ20fc!wp]d!wp%b!wp@a!wpFb!wp<g!wpSLfb!vb3c!vbAe!vb>!sf$d!sfAf!sf:!wHGiQ20fg!wH]h!wH%f!wH@e!wHFf!wH<k!wHUf!vOAi!vO:fV!#[nOifhQ1sfgO1Q1t!s,%u!s,%vfg!#[n%g00kkS2SQ1dfig00m4S2T!ti'LQ13O1g00nBS2Ug00naS2V!s8$o@S2WQ1DQ1sfh!#u-$10XS2X!s:/O7!w9$!t''120S2Y!t''YQ2U!s%$V!#jd$ZQ!sw&t!sc%Q!sr&t!sr93<S2[!sr-!se+u!se1u!se-g014HS2\!sj'5YS2]!sj%!v`&1SQ1v!sX$6!sV%6eS2^!sV$!sH$!sD'!#T5$184S2_!sA23!sA%9LS2`!wrMjfi!sg'<g01:_S2a!sK$!vk&!u~&!uF&!sQ'5!z#,!#5#HnQ20fl!|]]m!|]%k!|]@j!|]Fk!|]<p!|]S!y%$kQ!zu3!yr'!y-'sfj!y-/!s5&!ym/lQ!z\0!zO-k!zO1k!s`6!zJ:!s`0u!s`0\!s`&!z@7k!z@&Q!z;%l!yx+k!z;&Q2_!s<2!#7s$!z1Nmfl!sb'<Q!z+-k!z+%!s,$!u$$!sL'!z+2!us'm!vU<l!vU1l!vU3m!vU<!s`0u!s`0\!s`&!vU7l!vU1m!v?+l!vU-!s<1!vUTnfm!sb'!vU0l!vU%!s,$!u$$!sL'5!}YQrQ20fp!}Y]q!}Y%o!}Y@n!}YFo!}Y<t!}YXo!y><n!y>1n!y>3p!y><o!y>1o!y>3p!y>9o!y>1p!y$+o!y>-!s<1!y>Tqf!sb+!y>0o!y>%!s,$!u$$!sL'5!|k7q!uq<p!uq1p!uq3q!uq9p!uq1q!u[+p!uq-!s<1!uqTrfq!sb'!uq0!u<$t!s,%!u$$!sL'5!|/OvQ20ft!|/]u!|/%s!|/@r!|/Fs!|/<x!|/Xs!xZ<r!xZ1r!xZ3t!xZ9s!xZ1t!xD+s!xZ-!s<1!xZTuft!sb'!xZ0s!xZ%!s,$u!s,%!sL%5!{K0!u5$u!u59t!u51u!tw+t!u5-!s<1!u5Tvfu!sb'!u50t!u5%!s,$u!s,%!sL%5!zgMzQ20fx!zg]y!zg%w!zg@v!zgFw!zg<|!zgS!wv$w!wv9v!wv1x!w`+w!wv-!s<1!wvTyfx!sb'!wv0w!wv%!s,$u!s,%!sL%5!z'-!te$y!tO+x!te-!s<1!teTzfy!sb'!te0x!te%!s,$u!s,%!sL%5!y[K~Q20f|!y[]}!y[%{!y[@z!y[F{!y[;p+01A!y^S!wQ${!w;+z!wQ-|!s<+{!wQW}f|!sb'!wQ0{!wQ%!s,$u!s,%!sL%5!y6+_f}!tJ+|!tJW~f}!sb'!tJ0|!tJ%!s,$u!s,%!sL%5!xsHp+01CQ20!w0$!xy\p+01B!x|$p+01@!y#@~!y#E!sk'!y&<E!y&S_!sy$!wH+~!wHV!uZ$!vE%1v!u],!wQ,!s:&Q1t!s0+u!s0+!sX+5!y#&!tGQC!tL$!sm&A!tG6A!tG+A!tG+A!tG+AO1O5!x|JG!x|&E!x|`F!x|+D!x|?!uR$!y#ID!y#?I!y#S!wEQE!tO$!vk&C!uG&g01;oS2!tk$EO1Q1_!sz&!s6+Q2Kg01=DS2c!t1@!t#&DO1O8!v[$!si%!z`%L!s3$g01>TS2d!s\'O2S2eQ1FO!#`p2!x1$!#nl@!yP1E!yP+E!yP+E!yP+E!yPNK!yP&I!yP`J!yP+H!yPCG!yPIH!yP?M!yPO!sL%f0Q!xd%G!xd2H!xd'Q!x_IG!x_'I!sd%!x_-HQ!xM=J!#t;B!t`,I!t`RH!t`'!|d%!t`/I!t`>K!#pl>!z,1I!z,+I!z,+I!z,+I!z,NO!z,&M!z,`N!z,+L!z,CK!z,IL!z,?Q!z,W!x>,K!x>RK!x>'!sd$L!x>/L!x>>N!#v+B!tNKL!tN'N!tS$!tN/M!tN>O!#ru<!yd1M!yd+M!yd+M!yd+M!ydNS!yd&Q!yd`R!yd+P!ydCO!ydIP!yd?U!#4kX!x+KN!x+'P!u#$!x+/P!x+>R!#w{A!w,&!sf<S!#w{:!xj1Q!xj+Q!xj+Q!xj+Q!xjNW!xj&U!xj`V!xj+T!xjCS!xjIT!xj?Y!xjY!wD$S!wD>V!wDIT!wD+T!wD+T!wD+TO1O5g01?1g01?LS2f!t%$O1g01@kS2g!s5&f>O3Q!sC/BF!s5&WO1Q!sM%WO1f?O3!s4-!~d3W!tZ+W!tZ+W!tZ+W!xx%!w#%D!#qj'p+01XO1O2Q1nQ1!$3n/S2h!wY,!sX+t!sX-!sR+!sM5u!sM-w!sM2g01BaS2ig01D5S2j!tp&XO!w9$!s5$!sW&1S2k!t'/1Vg01ETS2lg01F4S2mQ1Dg01FTS2n!sm/O2O1S2og01H5S2p!sA/S2qO2Q1VQ2lQ!sf$Q!sa%!tA'O2S2rO1S2sQ!s_%!s?/t!t\&RQ1SQ!so%RQ2sQ2o!z4,!#Q$K^!}#&\!}#`]!}#+[!}#CZ!}#I[!}#?`!#K&Q!z,5Z!y+$!ys=[!ysI[!ys9Q2iQ!yi+!u@$Q!yZ3!xh3!ui+!yK$uQ!yF+!s<$S2vO2Q!xh2v!xh,u!xh1!uH7\!uHI\!uHF\!uHK\!uH,w!uH,!s<$S2x!uH5x!uH,w!{0Tb!{0&`!{0`a!{0+_!{0C^!{0I_!{0?d!{0_!xF$^!xFI_!xFF_!xFK_!xF,y!xF,!s<$S2z!xF5z!xF,y!zf>!tw$`!twF`!twK`!tw,{!tw,!s<$S2|!tw5|!tw,{!z=Rf!z=&d!z=`e!z=+c!z=Cb!z=Ic!z=?h!z=_!wu$b!wuFc!wuKc!wu,}!wu,!s<$S2~!wu5~!wu,}!yl2!tN/d!tNKd!tN+30!tN,!s<$S31!tN4!s9$!tN%30!yCPj!yC&h!yC`i!yC+g!yCCf!yCIg!yC?l!yCU!wL/f!wLKg!wL,2!wL,!s<$S33!wL53!wL,!#3`3!t/8h!t/,4!t/,!s<$S35!t/55!t/,4!xSNn!xS&l!xS`m!xS+k!xSCj!xSIk!xS>20!~pX!w,8j!w,'!w&,!s9&!}~3!sE'!th%!~2+!sx4!sF&!s&$2!sf6l!sfBl!sf,!x2I22!x2%20!x2_21!x2+o!x2Cn!x2Io!x2?4!x2S!vd1n!vdBo!vd,g01IXS36!#8d,s!vM$!sg%D!$-r$!vg&!$BY9f0!$BL'!vJ$!t&$7i241z!tr$4ftQ2hfEO6!st,1!$CO=h!su0!tX$O7Q!tr0t!t7+!tr03!$9r1!th,!sW$!z6%7!tc&q!wo,fB!tj/2!$:`2!sN+!st01!tg7u!t6+!tg04!$2R1!tg,!sW$3!tg0n!#<|+f?!tg/3!$3@2!sN+!st0!u]&g01J4!{LC5flushp,2ra!{Y/,2HH!{M%!}Z&F!sD$!yj$!sN&XQ!%Ed%{O1S37O2S38O2S39O2S3:!sa-Sp,1SO2S3;!s5$Vp,1S!%<#0!%C[329O1S3<O1S3!%9L$!s$-S3>O2S3?Q!t=%@O2S3A!t='U!{n$!yp&O2S3B!tB%!z+,2hO2S3C!sd$O2S3D!tx/!xg+!|K%1V!xx,!s^%E!s^+F!s^1[!s^3!wo+!#X_$!#B='!sc$G!sm+H!sm1N!u0,I!sp'!$VA,2S3J!un&KO2S3L!sd1]!tS3]!|q-!w4/Z!vo-2S3M!t]+N!sw/g01KMS3O!yF$!s}-!s8+Q2tO2!sb+P!s_/LYS3Q!s_-U!s_$!s8'!|<&2kO2!sg-RO2S3!y@$TO2S3UO2S3VO2S3WO2S3XO2S3Y!#9+$3:Q3Y!#8OI:!#8O%8!#8O_9!#8O&27!#8OA26!#8OG!sn$!#8O;<!#8OQ!v/&_Q3AQ3X!v8J>!v8&<!v8`=!v8+;!v8C:!v8I;!v8?@!v8S!v/%_Q3DQ3W!v8JB!v8&@!v8`A!v8+?!v8C>!v8I?!v8?D!v8S!v/%_Q3FQ3V!v8JF!v8&D!v8`E!v8+C!v8CB!v8IC!v8?H!v8S!v/%_Q3HQ3U!v8JJ!v8&H!v8`I!v8+G!v8CF!v8IG!v8?L!v8S!v/%_Q3LQ3T!v8JN!v8&L!v8`M!v8+K!v8CJ!v8IK!v8?P!v8S!v/%_Q3NQ3S!v8JR!v8&P!v8`Q!v8+O!v8CN!v8IO!v8?T!v8S!v/%_Q3PQ3R!v8JV!v8&T!v8`U!v8+S!v8CR!v8IS!v8?X!v8SPQ3Rg01MdS3Zg01O:S3[!#Ib%Up,1SQ3>g01PKS3\fnp!#ai$Og01QbS3]p-0Q1DQ2Ag01R>S3^O1g01RjS3_Q!s3&SJS3`Q1Df1O2S3ag01ShS3bQ1D!sE$TFS3cg01TjS3d!s;'UUS3eg01V4S3fQ3fg01VTS3gg01W4S3hQ!sQ&Q3eQ!sG$Q!sB%XS3i!sB:X<S3j!#vb$XgS3kQ1DQ!#J1$lg01YJS3mg01Z1S3n!sA$3O2S3oO4g01ZTS3pO7S3qg01[4S3r!t27f3O6S3sO7S3tQ2PQ3fO1Q3qO8g01[X!sX,gO2S3ug01\:f0f2g01\lS3vQ2=g01]FS3wO2S3xQ1I!s9&ff0f2O2Q3wO3dg01^R!u2%f1O3O4S3yi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xs$8i294__p!s4%9S3z!xA&1!#Gn%f0O2S3{!x+%|!s:&!s3$}!yz-8!s+$9S3~f0Q3@p!%G@$3i2:7__arith!tJ$:i2;;liafast_de!tn%;Q1OQ!ya-!yO$Q!yW&Q3aQ!yC&Q3c!w>7Q!x}9Q3sQ!x{9Q!xv'_1S4!tB$3oQ!y#%3>O2O3S41Q!x|$_TS42!s>$!yE%YO2S43Q10Q1{O1O3S44O4Q!y2$45O7S46!xg,!tI>Q!t-$Q!t%%43Q1<O3S47!sq&O8Q3uQ3y!x<%!x0%!x#%!ww%!wo%!wl+f1!#M$$f0!u4$!#NX$4!s'$9!s@&1!s@$S4:!#S7,;O1O2S4;O2!x45f0Q3;!x1'!w~%!wo%O:!$Fe$`7S4<Q1RQ3?g01`QS4=Q3!#zd$!s>$g01a\S4>!s;$!#T$$!sT$>!}$%4?O2!sQ'!si%bgS4@!si0Q1VQ!s9&!#PH,!%pJ%S4AO2S4B!t%&!sv%O2Q3ZQ!#4j'!#Qk/Q3\fop+01_!z&%Q3zQ!zi%K!sM+f<!uc1g01d5!#7w%3HWF!#ab+!#[r%!%T%+!#Pj$!%p%+!w++9O1!ti&!{I/!{L5g01eKS4C!z&$`Q1Df2O2S4Df!s@$iS4E!ya$O4S4F!{u[!#4c84O6S4G!zmB!|3&g01fG!s1$!#5y$!%xa%2S4H!|0'pO2S4IO3O3S4J!{K$!|0'O7!|&J!s]%!{tKi2<4__x!#:p$<!|&1!|,$2!|,+1nf1!tp$!#UE'!|-+1nf2!sA'!{z8<!|$,I!xX-!yR+=O4!yR/i2=1H!s1$=!|B$!{R'JQ!|82Q!|3&!#Yl,!tc$q!|8&K!|8/JQ!|334B!s_/!sT%O2g01fjS4L!tG-?!|S'1!#^13!s85MO1S4M!#Z=,!s$2S4N!}],!%uG-!%uM4!s+'!suAO!~#0!u&-i!~m/1iQ!~V%P!~V2S4Qf!#gm$h>S4RQ4QO1Q!uu0JQ!u%-4O!vS5!sO,!tB-4P!v|7S4Sf!s6$RQ4S!}q$iT!#chd!#c&$!sN%!#ch%!s3%!w$$4!#3N$p+02H!%6VNp+02[p+02Z!#i?%Y!$;`&!s0%u!s0+v!s0&!%kX$!#fl'[!%-jD!t,$!v@$!#jP-!s8$!$|G,!ss&!$}+8!si4t!si>!$tf8!si4u!si3\!si,!$mh5!sT'6!sR$^!sR'!sI$!sE-!$g_%!sB83!sB$!$\7O2\!t`%!sk,!$`V12Z!ww+Z!ww+Z!ww+ZO!%6WTp+02`!#LH%^!#LH__!#LH']!#LHB\!#LHH]!~p$!#LH9b!#LHQ!yK+]!{'I\!{'4\!z@6^!{'?]!{'4]!si9!{'=]!{'4]!{'6^!{'<]!{'4^!zg/]!{'1!sB4!{'W!sp%!sk-!{'3]!{'+]!{'+]!{'+]O!%7V:!t'$!w6?^!w64^!w66_!w6?^!w64^!w66_!w6<^!w64_!vr/^!w61!sB4!w6W`!t`%!sk,!w63^!w6+^!w6+^!w6+^O!%87Rp+02d!#39%b!#39_c!#39'a!#39B`!#39Ha!#39>f!#39Za!z4?`!z44`!z46b!z4?a!z44a!z46b!z4<a!z44b!yp/a!z41!sB4!z4Wc!t`%!sk,!z43a!z4+a!z4+a!z4+aO!%9,8!t%$!vI?b!vI4b!vI6c!vI<b!vI4c!v,/b!vI1!sB4!vIW!t`&!sk,!vI3b!vI+b!vI+b!vI+bO!%9]Pp+02h!}U&f!}U`g!}U+e!}UCd!}UIe!}U?j!}U[e!yG?d!yG4d!yG6f!yG<e!yG4f!y'/e!yG1!sB4!yGWg!t`%!sk,!yG3e!yG+e!yG+e!yG+eO!%:J6!t#$!u\<f!u\4g!u@/f!u\1!sB4!u\Wh!t`%!sk,!u\3f!u\+f!u\+f!u\+fO!%:qNp+02l!{{&j!{{`k!{{+i!{{Ch!{{Ii!{{?n!{{S!xZ'i!xZ<h!xZ4j!x>/i!xZ1!sB4!xZWk!w>%!sk,!xZ3i!xZ+i!xZ+i!xZ+iO!%;U4!s}%!tj-j!u-1!sB4!u-Wl!sp$!sk-!u-3j!u-+j!u-+j!u-+jO!%;vLp+030!z`&n!z``o!z`+m!z`Cl!z`Im!z`>32!z`S!x+'m!wh/l!x+1n!sB/m!x+Zo!vj%!sk,!x+3m!x++m!x++m!x++mO!%<Q/!sx%!te-n!teY3!xQ$o!sk-!te3n!te+n!te+n!te+nO!%<lM34!yi%32!yi_33!yi'31!yiB30!yiH!sn$!yi<6!yiS_!sy$!wc-30!wcZ3!vK%!sk%1!wc531!wc'!s0%u!s0+!sX+!%<rW34!tL$!sm&2!tG62!tG+2!tG+2!tG+2!$zoL38!y&&6!y&`7!y&+5!y&C4!y&I5!y&?:!y&S!wEQ6!tO$!vk&4!uG+!tf$6O!%7//!s6&!%%_K!uN$8!vQ$!sd%!zV%L!wI&!$|Y:38!%<VM!tb%t!s0+u!s0+v!s0&!y4L<!y4&:!y4`;!y4+9!y4C8!y4I9!y4?>!y4O!sL%f!%<V%38!xM29!xMR8!xM':!sd%!xM-9!xM>;!%<VK3:!t`R9!t`';!sd%!t`-:!t`><!%<VK!t`%t!s0+u!s0+v!s0&!z,L@!z,&>!z,`?!z,+=!z,C<!z,I=!z,?B!z,W!x>,<!x>R<!x>'>!th%!x>-=!x>>?!%<Vi!v&$!tN$?!tS$!tN/>!tN>@!%<VI3>!yd+>!yd+>!yd+>!ydND!yd&B!yd`C!yd+A!ydC@!ydIA!yd?F!#4kX!x+K?!x+'!w[%!x+/A!x+>C!%<VD3B!sf>D!%88G3B!xj+B!xj+B!xj+B!xjNH!xj&F!xj`G!xj+E!xjCD!xjIE!xj?J!xjY!wD$D!wD>G!wDI!%TM'3!%TM'3!%TM'!u0$5g01jjS4!$$d^Q2Z!$4a$g01l?S4Ug01ljS4VQ2Z!&5c&!s%/ZO1S4WO1S4XO1S4YO1S4!s:$[O1S4\O!$5x$!$5k$8O1S4]O2S4^g01mBS4_g01mgS4`Q1DQ4VQ2lQ1Ug01nFS4a!tY$YQ3vQ1!$<q$Q4\Q4]!s7&!so%bO<!$>w3!$62%!$6,+!$3|?3g01nhS4c!$4x%!s~%d!$44%!$42:Q4^f0!$2W$O4i2>7!$@j%!s9$>O>Q2L!wE%g01oOS4e!u:$Dg01olS4fg020HS4g!s<%O2S4hQ2Zg020hQ1F!wy%2sp!w~1O6S4ig022;S4!u2$1DQ1SQ1SO4S4kO4S4lO3g022[S4m!sF&4lO3!z3%1_Q1R!#|>'g0238S4nQ1<f0O2S4o!wp%4oQ3CO2O2S4pf4f1f2f1!sG%qO2i2?2Hx!{H$?!s+$!t#$4p!{40!%W:1!sQ$!{4$!zUa4W!$=W%4UQ4VQ4WQ!ys+!&~[$!'0=$4r!x/&sQ4_Q!yn1Q4a!s^$r!yX'r!yi+!y^e!yS&!sy$cQ!yVFs!yV,!yK4Q!yF'Q4fQ4h!u+$iQ!xR%tO3Q!xM,t!xM2!#uR&!x>/E!x>%uf6f1Q4q!#4R%!x0/u!x00L!x0zX!x01X!x0,p!w{&v!w{:XQ1p!~f'pO2S4w!w~l4I!wvJv!wvOX!wv,x!wv0x!wv2[!wv6G!wv%yf8!wv;y!wv0N!wvzZ!wv1Z!}$0eO1S4z!w~&{!w~:ZQ4z!|{'z!|{uz!|{L{!x'OZ!x',|!x'0|!x'2]!x'6M!x'%}f:!x';}!x'0P!x':g023bQ1F!x&/!#8`3p,2HLO8!$yp%!$v&,g0257!sdLRQ1Y!$y;,g026M!scRY!sc-7c!scK3Bp+03O!'8Q-p+03U!#B}-!#BZ$V!'6B%4]!'7c$4~O2Q1Qp,1S!#CT0!sU11Y!sU%50!sU$Q!%pE'!$z102!%yZ$1S5!s,&2O2S53O1S54!t'>LQ3<O1S55!t3&6!t3%!%#K6!$G;,!#Qe$S57!s,%8!tI%O1S59O2S5:O1S5;!tD@1gO1S5<!tD&=!tD&!'H%1!s%+|!t/'!t3%>!s,%?O1S5@!t5A1Q!%;|$S5A!t:&B!t:,2Q!sq'CO1S5DO3!sn<!up%e!tP'E!ss&FO2Q5;O!&mvNp+03Y!#JZ%W!#JZ_X!#JZ'V!#JZBU!#JZH!&n0;p+03!&n3R!vi/XQ!{TBYQ!{F$!zj7YQ!zT$!yg7YQ!yQ$!xs7YQ!xX$!xC4YQ!w{6!sa1Z!tZ=Z!tZ=Z!tZ=Z!tZ:Z!tZ3!yUJ]!yU&[!yU`\!yU+Z!yUCY!yUIZ!yU?_!yU^\!wX=]!wX=]!wX=]!wX:]!wX5!s_1^!t==^!t==^!t=:^!t=1!xmJa!xm&_!xm``!xm+^!xmC]!xmI^!xm?c!xm^`!w;=a!w;=a!w;:a!w;3!s]1b!sx=b!sx:b!sx/!x3Je!x3&c!x3`d!x3+b!x3Ca!x3Ib!x3?g!x3^d!vv=e!vv:e!vv1!s[1f!s[:f!s[,!wQJi!wQ&g!wQ`h!wQ+f!wQCe!wQIf!wQ?k!wQ^h!vY:i!vY,g0298!te$!%@h$=Q1Dg02:ZS5G!$`l+SO2Q!#DU%3O1n010!s#$20000S5H!#Jq$5HQ1YO2O2g02;7!sz2Q!su/pO2!$X3'1S!su3I!su&I!su,<Xp+03j!wb++03ip+03KO5g02>6S5J!$1t$3jQ5:Q4XQ1`!sK$!#bH$2?>!vi$!sf/jp+03LO5Q!sa+k!#G441Q!#Fr-KO2S5L!t+$a!si$!t+&@Sp+03l!t+/kp+03M!t+/l!t+711!#IF'!t1%MO2S5N!t1$!y1$k!t1&A!t}$m!t1/lp+03N!t1/m!t1-5!su$OO2S5P!su$W!sZ$!su&C?!{@&!$s:3!#I|';!t_%QO1S5RO1S5!%~=/S5T!sX$!s8'!#Kl2!s%%5RO!#IF/UO1S5VO2S5W!xE$DUS5!wq'nO1!x^$g02E7S5YQ1U!s@2!#N~%!s;+!sR%[S5Z!sO2O3Q!s:+o!sc'2=Q!s{-40!s{64!%T:%!#3SF47!#3S$45!#3S^46f0!|-$C!u$$b!s2%f3g02F8S5[p+044Q1V!tn&4O!$aS'O2O2S5\!s<$!|O3]O1S5^Q1aQ5]!vE&GZS5_Q5]Q5^O2Q5]!sY1!#4t?43!#4tG44!#4t=49!#4tO1!wn,1!wn'!#_9%!t9$2!wn%!%_6$bQ!vF%2!vF,2!vF1O1!s^-3!sp'a!uR$!sp/a!sp&3!sp,3!sp5!s^+3g02I;S5`!tg,!wg$D!yXJ!%MF%4!%MF,S5a!y[V9!y[-f2!u>,7!u>,7!yP3!$WW$5_Q5bf2O2Q5b!y%O!%N8H4!%N8>4!%N8;S5c!y+7!s-$4Q!w5&a!w5C!vhd!u:,!v?%_Q5b!uN-!vQ8!u0AX!y</!u7'O2!#4F&!sB7S5dQ1R!ue/b!sB-e!tu,!s^2!#5Y%!sA$5!sA+5!t=$!#5`+!sE$6!sE+!'zK%R!s5,!sI,!#5nK=!{<&;!#5n_<!wO'f3!w@$!{6$:!{6,:!{63f!ty&:!vp%f!{4O9!{4I:!{4??!#57U!yb'!w6&!yl$g02IYS5gg02J:S5hg02KHS5i!#=y$49g02LTS5j!w%$g02M^S5kQ1DQ2?Q1Dp,1S!s0%Q53!s9&!#:J$!s:$!vZ%8O1!s6'!#=U'!s6&a!sF2b!s6+AQ1DO!'rS'!s$%g02N;S5!#wp$OHS5m!#~=$!sX$1u!s0&g02P[S5n!s5,RAS5o!s5&O4g02SgS5pO4S5qO3S5rg02U1S5sg02V?S5t!#}b6!s%X4\O1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>Q59Q4XQ!uG/!s@%?O1S6@O1S6AO1S6BO4S6CQ2?Q!xn$WMS6DQ2Cg02X[S6Eg02YMS6F!{g+1S6GQ!s\%H!s\%Q5sQ6>Q5O!t>,!t%%IO1S6JO4S6K!sP1K!sP-!sK$LO1S6MO4S6N!sP1M!sP-!sK$OO1S6PO4S6Q!sP&!t}'Z[S6RQ6PQ!so%SQ2AQ5hO1O3S6TO3S6UO3S6VO3S6WO3S6Xg02[MS6Y!{T'!#IC-!yl%!s0'f>!#8X&!sB,D!#=_&!s9$9O1f0O3!#6{%!#r}$!%BYA!#q~?og02\]S6ZQ3o!#q{A!tB$8S6[!tb+f0!tZ%1!s>$\f0!#4v+O1!#rM$!s+$;g02]DS6]!uN/!%<X$nQ4]Q2lQ4XO1S6^O2O2S6_O2g02]dS6`!sX-6_!ufI!%<JPq!v?CQ4c!%Cv,0Q1\!xY%a!%Dn&6b!%;g-!t5l:O1O3!%<p'S6c!%<>BS6d!w`$_Q3{Q1Uf0Q1^O2S6e!#Ly$3}Q1Uf!%@q-!~,$fO2S6gO!$5G'!x<'h!x</p+043O2!xA/O3O6O8Q1xQ3_!'l'$6iQ6i!#9[&?Q6iO1S6jg02^GS6k!{c&:!#:?$g02_MS6lQ!#8B$<Q!#8=D8!#8=/9!#8=A9!#8=19!#8=:Q5lO3Q!#83'9!#83'9O1Q!#8-$!s0$o!s0&O4Q5pO4S6mQ6>O2S6nQ59O2O1Q4XO4g02`WS6oQ6if0O2S6p!#WK%Dg02a9S6qf0O1Q6lQ6mQ6BO2O3O2i2@2bs!x3$@O2eQ!#;^+Q5qQ6CO4eS6rQ5gQ5hQ5rQ6HQ6W!{r`!zIF!z9'!%D%H3oQ3m!%Dx&!#@P&S6s!%D9I!s]$!zp$!#Qs$f!#A>,!zU/!zR/f8!zO1Q1RQ6l!vP$BO2!s1'GO2!vq6H!vq$t!vq-KQ6VQ!#7I-!#V^+!#4]$!y|'f;!#7I&!sB,!#7I'!sK+!#7I'S6u!wp,!{H%3^g02b6S6vg02bbS6w!y5%cK!s-%d4!s-&U!ux&g02e3S6x!sf$!'L9%2S6yO3Q!s;&VO2S6zO3S6{g02e\S6|O2!y/'O3!$'j+F!y1`4HQ!#8w/!y1K6ZQ4H!%S&N<S6}!vO&!#9_$!vp$!s2+2O3S6~!y//!s+$<S70f0!w_&!+>W/p+03eO!%P2/Q6]!x1-6_O2Q6`!s80!w~5Q6vQ!wt$!w>&4WO2S71Q6{O3Q!w9%!sM72ZO2!s7'yQ!wn$72!sX+!wk'S73!wp/C!t/$!s+%Df2!$0m&O4f!$0y'O4!#;;Z!$1QD5SO2S74!~4$!%PA$7O2S75!#>b'!si?75!~l,5VO2S76!%PY5!#4JX6ZQ!tT,!sr'6cO8!yoJ77!x@&!#aT$5!%^P$78!#3|$5VO2O2Q6~!sE&1Sf2O2Q1Uf2Q!#;l1!z:49f!$kU,!zD,f<!z<%4!#<+8!#;|-6jQ!#;o2Q6nQ5O!#9V'Q!#9G+Q!#9B0J!#9B$!#9<;KO4eS7:!#5I,NQ6U!#5I/!#g'+!#5,$!s0'f=!#WF/!#5I0!#<\&!#El36[Q!#DA$ap!#DA6!}6$a!}64a!}646dQ!#?s$!sn'p+042!#?s:!vmGK!vmFM!vmBN!vm$;!vm-QQ6T!vm0!#ig+!vQ%!s0'f<Q!#_D-!vm1b!vmDb!vm=b!vm4b!vm=b!vm-1!vm_M!vmFP!vmBQ!vm$<!vm-!#Mm'f0Q1U!#=e&PO2S7=!s4'MO2S7>!su6SO4eg02fHS7!#OK$rO2S7@O6!s$,g02fiS7A!s^/!#ON%CQ6XO3O4S7BeQ7Bg02h6S7C!so$!t6':Q6mO3S7D!s['S!s/'!#P='!#Pp&!#QK'!#Q~'6C!#PB,7E!#Ea&S7FO3S7Gf0O4Q!th+:Q6mQ7GO4S7HeQ7Hg02iJS7I!#ZJ%!#ZG$=Q4~O2S7J!$3k<4=Q50O2S7KQ54O3S7L!sG66O2S7MQ5;O3S7N!sG6=O2S7OQ5@O3S7P!sG6BO2S7QQ5DO3S7R!sG6FO2S7S!t1&T!sG527O2S7UQ1Qp!#H@%3S7VQ3]O2S7WO2S7XO2S7YO2S7ZO2S7[O2fTQ7IQ7LQ7[fP!s1$NQ7ZfL!s1$PQ7YfH!s1$RQ7XfD!s1$TQ7WfC!s1$VQ3]p!#f~$OO4!s$/!tl,!vx$Q!#Kw'=!#KwE9Q!#Kw-:!#KwA:!#Kw1:!#KwI!$m%'!s0$!#Kw$:!#Kw':!#Kw+7\Q6>!#a@27K!uM&7\Q5tQ6?O1S7]!sL4M!sL+g02ieS7^Q6>Q6FQ59O1O2S7_O2O1S7`!s\0O!t&,6FQ5!t&$a!t&4Q!sL1CO1S7b!sL4SQ!t'2U!u/1@O1S7c!s]&3]!#c++O2O2S7deQ7deg02k3S7eQ7\!z&&?Q4g!#H<$lAS7fO2S7gQ!$Z:$7fQ4]Q6>O4Q2?Q!s=/1YQ7]!s=555Q7_!s=6<Q7a!s=6AQ7b!s=6E!sk81NQ7cO4Q2AQ7g!y$3S7hO3S7ieS7jQ7iQ7IQ1_Q3;Q1Up,!&Fk5!s%~!s%K5UO1S7k!#|7-!s$5S7l!sGA!s$ES7mO1S7nO2S7oO2S7p!yY$!$'K&53O2S7qQ1UQ53Q!sM%rO2S7s!sM/!|W%2S7tQ1U!s3$Q1LQ7lO1S7uO2S7vO2S7w!t$0!~S%!%wQ$7x!#xH+;O1Q!s[%yO2S7z!s[1!$#q,7{!s[$!#32'!s[%|O2S7}!s[1a!t8-~!s[$a!t8080O2S81!s[1b!s[,82!#k~+!s[,3O2S84!#6u$85O2S86O2S87O2S88O2S89O2Q7IQ3;Q7o!%wA2@p,!vU$23O3S8:!#@7/!%vM-!#WaT!%}>J!#Wl$!#KI$!xF$8;!#Q7N9S8<!tr&49!#^v$7nO!%|_5S8=!%|b'!ug+>!#B'/4Q7IQ7sQ89!s/$qQ7r!u{b!#O=\!~i3[!|9-8?O2Q3m!#g/-s!#U;KlQ3mg02mO!wC&!#Oc%2O2O3S8@!wBRA!&-H/8?f0O2f!#wm&SQ2df1!t&$S8B!w[9Cf0Q39!$W6&27!#UR1!wEys!#^bF!%|DS8@Q4cQ!z}TD!&,=0f0!%|#'UQ8B!{4<Ef0!w9%!vZ$O2S8F!vd;!{?&wQ88!s/$tQ7vp!#A}%!&%h/7!#W}3!#Wf$f1Q4D!#Wkx!#W`/!$mr%2S8G!{@'4G!#W0a!&3D'8GO3Q4cQ!#l~'!#4NUuO2!sc&S8H!#WpJ!xW'I!&%j-Q78!#WW%Q1Vf!$'j$1^!#Wh&7u!#Wf<!xo'Jf0Q5W!#^y/4<f?p+047O5!xn6zQ87!s/$xQ7y!#8W1!#;='=O!+}+$!s5,!y@$!}M~!}M/!#qX/8H!|QKK!|Q/!#pU$Uf!#;f&L!|L7Mf0!#>>/=!$,9$!uj>!vc&}Q86!s/${Q7|!#8l~!#8l9!|>&!#8H&S8N!#8K1q!vSKO!#7a/5!&?'$8Pf1O2Q!&>v78Q!z02f?!#7T~!#7TP!#c?6!yWMR!#7&3!#b>%!yT9Sf0Q5T!v#=!yB%81Q85!yB$~Q80!}#6a!}#1a!z;-5!vx7Q8KQ!zx/a!zx-!sc>!t\&4Q3]!s/$2Q83!t\6b!t\1b!sw-4!t\Gb!t\-!sc>O4!#Tk8!#Fo%g02n2S8T!#Tm%>!#TmE:!#Tm/;!#TmA;!#Tm1;!#TmI;!#Tm';!#Tm';!#Tm';!#Tm+8UQ6=O2S8V!#=Z%VQ7nO!$Z`&!#IN&8TQ8UQ6?O2S8W!sO&W!sO>@O2S8X!sO&X!#:$$!sO8AO2S8Y!sO&Y!sO>IO2S8Z!sO&Z!sO>LO2S8[!sO&[!sO>OO2S8!$zW%8\!sO'!#U:38]eQ8]eg02o<S8^Q8U!#U5%4`Q1DO2S8_Q4j!${'%6=Q7nO4S8`Q2?Q!s@0?!s@&a!s@4@Q7uO4S8b!s@4A!s@&c!s@4I!s@&d!s@4L!s@&e!s@4O!s@&fQ2AQ8_O1S8g!#UH18hO2S8ieS8jQ8!#UH$!&Nv+!yt,=!yt+=!yt+=!yt+=O1Q2Vf0O6S8k!v~&kQ1LQ5QO1S8l!vu%mpB112!#Yq$!t2Z!&}>&O6S8n!t7&nQ1LQ7kO1S8o!t7%p!t7%S8q!t:_Z!t5%r!t5&rQ!t,'s!t,'t!t,^4W!t,%u!t,&u!t,+v!t,'w!#S:%xO2S8yO2Q1Dg030KS8z!t5,f0O2Q8mepB0123Q7IQ8qQ8y!sR%1iS8{!tW,!sR%p!sR/tQ8xQ1DQ8{!tt,!sM%s!sM/w!#z^%8{!u9,!sM%v!sM'!#63+!v42g033GS8|!#60%@!#60E<!#60/=!#60A=!#601=!#60I!wkD!#60'}!{D%3S8~!wu&~Q!{<%!{998|Q8}!zl-3S90!s_%90!xV&!s_@Z!sZ%1!sZ&1!sZF!yf$3S9!#I&%92!sZ1!#5;+S93eQ93eg034RS94!w]&?!w]F;!w]0<!w]B<!w]2<!w];S95!w`2<!w`+<!w`+<!w`+<O1O4S96!wc$!#5J22VQ8l!s=6!&=B%8o!sB6Z!s=84W!s=%!#61+S97O2S98eS99Q98Q7Ig035aS9:!#pp%>!wP$jg036oS9;Q2=g038;S9<!$D]%!#Y+21Q!%+&$!#Y1'9=O3S9>Q2CO4S9?O4S9@Q1_Q!t13Q!t+$Q!t#&9Q5KO3S9AQ3wO4S9BO4S9C!s^EKQ!t>%D!s^&EO4S9F!#3}$9G!#_}$!#50%PO2S9H!s4$!$d3$9=O!&RF$S9I!#H#bt!#[bMQ!&_U15OO2!$@,+!#GvH9J!tz&!&bk&!&Tp$!sq$!#Ws69K!#bj/5O3S9L!#EH4!#bj~!#V&0!uq%9=O2S9MO3!&X</S9N!u}KO!#bx,!&Wl%!xE-P!v$7Q!#c'/!v$$R!#Ge2!#4H&1VQ6lQ8}!$@-$9S!w#&!t:%Q9!yZ0TO2eg039GS9UQ8}Q9>O2eQ2=p-0Q4m!zu'?O3S9Vg03:RS9W!{A0e!sJ0XO4Q!so&XO2!$WT,101eQ9@eS9YQ7IQ9CQ9G!{M$!#=Z':!tp%5L!th$!#Dx%R!|s&2S9ZQ!&jt%3;\S9[!tS+5;!$$I$3wO3S9\O!&`>%Q!#PzoqQ45O7S9]!$I^C!|WU9O2S9^O3S9_!ya+`!zOP!v?%aO3S9b!&_h0!$BWH_Q3{Q48O2S9c!y]/f1!tl&dO2S9e!zk+!t>%f!wo&!$B~0!za,2S9g!}c07IQ9ZQ9\!wg&!%Dn_9^Q3mQ9!#`B'!%Df:9Z!%Df&!s+$>g03<\S9h!yU,:!%LE'!#6Gf9`O!&lrN3|Q9e!~N5Q!#5=~!#5=A9_Q4IO3S9i!&fKO!uM0!#5/&Q9d!${]$!&nk8Q!#4r0!y-&4Ug03>1S9j!#>}'4X!#4m%!$|L&pO2S9k!%Kz+9jQ2lQ1Rg03>K!s]+!sU'!$p%%!$Jo&!%QD%4w!%L3b6s!vA$I!zCDk!%L'2S9lQ1!%KL&5:!%KF-1VQ5:Q6^O2S9m!|n$+03Mf1g03>mS9n!s[-nQ1<f1O2S9oO2S9pQ1UQ9oQ9mO2S9q!#6A$!s<+!s~%!&jG$O2S9rg03?TS9sQ9pQ9q!sO4Df0!#K%&pO1S9tO2S9uO2g03@=S9vQ9pO1Q4!#G;$DQ1U!sY0U!s=&9vQ1U!%\o$O1i2A1y!sH$A!sN%S9w!u#$o!wi&!u>%xQ9mQ9ug03@[S9y!t/'!s%/V!t;0!s19V!sS&!t%$g03AA!s7%g03Ad!#j|$0O2S9zO4O2i2B1m!s`$Bi2C1n!s1$CS9{Q5:Q5:!tn&5:O2Q6^Q9tg03BH!z;&!s%%2l!zA$!tZ84`!sg&2lf0O!$jQ&3!zG-S9|OBO<O6f0O4Q!wc$BmS9}!'SA14!%&5$2S9~O1S:!'T$'lQ9~!s>$:1Q9}Q2rO1S:!#vl'sO2S:3g03CRS:4Q1YQ37O2S:5!wn$S!&{c$:6!sU&37!zJ%1SQ38!#n-0S:7!#8k&!sY$8Q3]g03D:S:9!s}%f1O3pB0000i2D2Ha!u_$DS::Q!sS$!t1'!s~/!sF$;Q!tg%1]O2S:<Q!t\+1]!t\+1^!t\3=!s|&!tL%1]!tL,!tF'>!tF0!sh0!sF$?!x+'!~f3F!#klv9_Q3m!$Ri+!#75AHQ4cQ9i!#i74!#?bWo!tIT41!tI+S:@!#u'H!{v'!#?'$Vf0!#?$$:A!#~<$Uf1Q1VQ:A!#47'!sQ%!#u@&Uf2Q4:O2O2S:B!#u:4f0!#5K%9O2p,1Sf7O3S:C!#6Z$i2E9__sat593!#h%$Ei2F!s9+!#6x$Fi2G!s9+!u<%Gi2H!s9+!uI%Hi2I5cstr!#7]$Ii2J4cstr!s4$Ji2K3Hx!sA%K!~&&!%[e%O8!#i/2!#HA%!u|%D!#HT-5KO2S:E!#Fm,!#Fb&Q!#F],1QQ:DO1g03D^S:FQ2dQ5K!$bP%!#Ft%O2O2eQ!#Hf09AO4!#I>4BO3Q!#I6:BO3S:G!#I6':G!#I65CeS:HQ7IQ9F!#mL%!#I6+LO2Q9IO2S:!s<'!#RF$2S:J!uM85LO1S:K!#I4,:L!#I4`!#Hmg9b!#HT&:MQ9N!#A0DS:N!~:$!#Ga,9fO2S:OQ9P!#A,0S:PQ!#G;4:JQ:L!#G;ga!u7$M!#?vB:J!#G;0S:QQ!#G9-L!#G9o:M!#RvI:R!#G<+:O!#Rd5:S!#G?~!#G?Cb!#G?$:T!#G?US:U!#GB3f!#GB>S:V!#GE2!#Db/L!#Db2L!#Db$:W!#6<$X!#De%Q!#D`+L!#B>$:Y!#Co%:WO2S:Z!#4&$!s<+!sr%!#DV':[Q9sQ:YQ:Z!sJ39tO2S:\O2Q9vQ:Y!#D<?!#Co'9xQ:WQ:\Q!#C_^9{Q5LQ5L!#Bu&L!#Bu&Q!#A}-S:]Q:[Q:0Q:1Q:2Q:3Q:5Q:7Q::Q:;Q:<Q:=Q:>Q!#>C~!#>C6b!#<xS:T!#>C4!#=$]KO2S:^!#=$0^!#=$+!#<h6Q!#<T&!s+$E!s+$F!s+$G!s+$!'5H$IS:_!s/$J!s+$!#;cD:EO2Q9T!zA&!#8v8:EO1Q!#;@$9=!$`K%S:`!#;C>D!#;C6EO3S:a!#;F;!sE$b!#;F+b!#;F5Fe!#p~'g03E>S:c!ss/!#zM$!sv$O2S:dQ9?Q2?Q:dQ9B!s/'EQ2AQ:dO1S:eO3S:fO3O3S:gO4S:heQ:hg03FMS:ip,2fxQ1dg03G_S:jQ5|Q2?Q2=Q2C!s/-AQ2=O1O3S:kO3S:lQ2?Q1?Q7fO1Q6oQ7f!$ud$!s<5J!s<8M!s<8P!$nf$!s<&!#m_+S:mQ7hQ8hQ:gp+04AQ!#o->=Q!#o-->!#o-A>!#o-1>!#o-;:nQ5l!#o++!&?|'!s0$!#o+$>!#o+'>O1O4S:oQ5pQ1~!%=+%?Q21g03I5S:pQ6FQ2!yy$qQ2?Q7fQ5t!',G%!s4+!,D=&!s9&7]!sB,4W!sP/4X!s40Y!s40Z!s40[!s4+6>!s=,5u!s=,J!s/'P!s/'M!sO-y!st/5z!s40{!s40|!s40}!s4'g03JDQ6fQ7^Q6JQ7c!~k$!sO+60!s]/61!s402!s403!v8,_!s/'a!s/'b!sA35tQ68!sf09!s40:!s40;!s40!#u3%!zT$3!s$aS:rQ2?g03KRS:sg03L^S:t!%8T+6PO4S:uQ2?Q:sQ!s@&9Q4X!vN$B!%#P$4!~<$s!}G%vO3S:wQ2UQ6OO1S:xQ!#uA$!$-2'!$,y'!$,h'!$,W'!$,F'!$,5'8fQ!#vr4!#u/$7mO1O1S:y!#w#<!sB8Z!s=84W!s=9X!s=9Y!s=9!t&:[!s=9\!s=85u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!w{962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=%!$5N2!s$cS:zQ2?Q9;Q9>!s/'A!s/'DQ2AQ9;!}s%{O3S:|O3Q2A!#=k%9;!#?`$}Q:|Q!$9P%!s%$7fQ1DO2S:~Q4`O2S;0Q7fO2S;1Q4jQ!s4$Q4jQ!sE$Q4j!sV%!%Dc$O4!$v6%P!uz%!sYEK!sY+M!sYKO!sY+J!sYK9!sY+BO4Q2AQ;!#>4-;2O9S;3Q7GQ3vQ4gg03MjS;4Q3_!$u'$2S;5!t1$!s9+Q!sU$O4S;6O2Q1IQ;5g03O9S;7Q1dQ!#@m$3wQ:lQ:mg03P@S;8Q1~!#?E%!#d4$:nO2S;9Q:gO5Q!$v?&8Q;6O3dQ3xg03QRS;:Q16f0O1Q16f1O!$c}$IQ16f2O1!%2f-Q4nf3f2O2!s/%1O2O3S;;!#Fz$!sI,!$\f$!s/$0O2!sc&6f3O1!sA$!%R:%S;<Q;;!sB&4O1!t$$!sB&g03R0!&Gm%3f0n20!#E-&12!s-%0i2L2b!#GS$Li2M2b!'ej$!-C;$CS;=Q!uM4;!$T`$L!s+$M!s+$CS;>f0Q1<Q20Q1QQ1~O1S;?!#of&~O!%`b&4n!sK%!uO$Q1<Q;?O2O3dO4i2N2H!%#?$NS;@f4!-W-$f0OL!%X8,_g03RTS;A!$44%B!$44E>Q!#D+-?!#=]$!#D+;!sF-b!s6+!$8kE?!#D''?!#D''?!#D''?!$8k+;Bg03S_S;CQ;3O1S;D!y0%_Q2<!#KM%!-Id$3TiS;Eg03V7Q7hg03WEO2S;FQ;D!#AW$CO3S;G!$tE%1J!yG%S;H!$zo%!+%M%S;I!#Ml,0!vb%XNS;!%ne%4@Q;BQ;3O4!%\'4!++=%4!++=$S;K!sC'f0!$u[%!uD$YXS;L!uD&MO2O1g03Z`S;NQ;B!se$g03[mS;O!sJ&PO3!sw$!&'s&!z'$2O!%]i-_Q!xR+C!xRF?!xR0@!xRB@!xR2@!xRJ!,5e'!s0$!xR%@!xR+@!xR-QQ!xE0!wl+!wc+E!wr%RO3S;S!wf2Q!wa+AQ;Q!wa:!,;6%4!,;6$S;T!wa5QQ!wT%Q;NQ;Q!sv&!wB9!%b'IE!tC&C!tC&U!%jD$;V!sT$!%b1PDf0!%b%+BQ!%b%'BO!%b%0;W!wl&B!s7$!%ap?A!$tw-O!%ap;B!#PY$!%ap8G!w`%XO!%j%6;YO!%av60!zr3E!zrFA!zr0B!zrBB!zr2B!zrJ!&d]'!s0$!zr%B!zr+B!zr-Z!zr=;XO3S;[!zf<CQ;Z!zf/;U!zL5Z!zL/Z!s\&!zL3!vc0F!vcFB!vc0C!vcBC!vc2C!vcJC!vc+C!vc+C!vc+C!vc-\Q;Df1!vc5!yu+!+6Q%S;]!vl<DQ;\!~T:!+9<%4!+9<$S;^!w-+1!w-'\!w-/\!sv&!w-1!~LJI!t;&G!t;&_!~L&`!~LVH!~L/F!~L,F!~L3a!wa&F!~LEE!~LIF!~L?K!~L%b!~L9c!~L:!za+H!zaFD!za0E!zaBE!za2E!zaJ!&k_'!s0$!za%E!za+E!za-dQ;Df3!za51Jf6!v+%eQ;bO3S;f!za<G!uv&I!uvFE!uv0F!uvBF!uv2F!uvJF!uv+F!uv+F!uv+F!uv-g!#4X/_!|P+4!|P'g!|P/g!ue%!|P4!vZ47!vZ%h!yo&L!s5%iO3S;j!vf<H!vf&J!vfFF!vf0G!vfBG!vf2G!vfJG!vf+G!vf+G!vf+G!vf-k!#4R9!+CV%4!+CV$S;l!w$+5!w$'k!w$/k!sS%!w$0!#4PIM!t9&K!t9&m!#4P%n!#4PUL!#4P-J!#4P+J!#4P2o!vp&J!#4PDI!#4PHJ!#4P>Of!%zh9S;p!#4M9!zX29!zI%q!sw&!-Zr%S;r!zU<K!zU&M!zUFI!zU0J!zUBJ!zU2J!zUJJ!zU+J!zU+J!zU+J!zU-s!~=0m!z;+8!z;'s!z;/!t'$K!z;3!v%-L!v%&N!v%FJ!v%0K!v%BK!v%2K!v%JK!v%+K!v%+K!v%+K!v%-t!}X:!+Jv%4!+Jv$S;u!vC+9!vC't!vC/t!sS%!vC-!}VJQ!t7&!-ZW$S;v!}V&w!}VVP!}V/N!}V,N!}V3x!vn&N!}VEM!}VIN!}V?!-[=;S;y!#>}:!ys'N!ys&P!ysFL!ys0M!ysBM!ys2M!ysJ!,KH'!s0$!ys%M!ys+M!ys-z!|v0v!yY+<Q!%P}-Q!uPFM!uP0N!uPBN!uP2N!uPJN!uP+N!uP+N!uP+N!uP-{!{b/{p!z~$!{b0!{M3!+QD%4!+QD$S;|!v'+=Q1Q!#w{$;}g03]6S;~Q;~!sS%5;g03^>S<0Q4X!{7,O!{71O3S<1Q:KQ!sM&b!sJ&O2S<2!tc+S<3!$,~+!wY%!tT2!wY+R!wYFN!wY0O!wYBO!wY2O!wYJO!wY+O!wY+O!wY+O!wY,<4Q:qO2O1S<5Q;NQ<4!v`%:w!w\>!,Rk%4!,Rk$S<6!v-+>Q;}Q!wO+QQ5;Q!wJ2P!wJ57!wJ3P!wJ%8!tQ+!~a%ef0O1Q<3Q;=Q!#dD'3Q;}!$M`&2!#d<23!#d<+}!#d<%!#d6%<9!#=\&K!sP$2Q1OQ1P!s2%O2dO3Q;}O3S<:Q5`Q1=Q;}!sT$!v%3U!v%&!-cz$S<;!v%+@f0!v$,S!v$6R!v$/S<<!v'%=!v'3R!vG$!v$'i2O1b!zL$Of1Q23f0O6!td5T!td&R!td&>!td+?!vP$!te'R!te6Q!wg5?!tb3Q!u%%@!te+g03_;!'#~]!u'$!vG$!te%<<Q5:!xy$!$D'H!$MxA6ZQ!$dx'!$d'E!yY$:AQ:AO!&48%!$cK$!%j}0OCS<A!#<ZRTQ<=!#<X%RQ!xb$<S<Bg03`\S<C!v`bU!xE&T!xE6S!z+1D!xH%E!tZ&SQ<DO2S<F!xO&SO1Q5Lf0!wDfb!wD$b!wDS^Q:^!wD?S<GOC!wDSUQ;~Q<E!{53S!|q&5_Q!ux/O2O<g03b5S<H!#BrF!&zb%4!&zb_4X!#Bl-V!x/,V!}N1!tu&V!#BiD!&{0/S<IO1S<J!#Bo:!-R1$<K!#Br:!&{9MfBQ<H!vM>X!vM&V!#4S%L!#4S'CQ!/?8'!vaXW!va/U!va,U!#FO1<M!ul&U!vd,!/?_-C!vD/1JfC!%nG$<N!v{,T!v{1OO1S<P!s]5:O2S<Q!w,,U!w,%R!w,21JfEf1O2!w3&Zf!s{$S!w6A!#7u+U!~V6T!~V1T!{O$!{f2T!{f%S<UQ7I!wo5!,d-%4!,d-$S<V!wo+BQ23Q<U!wp]VQ<U!wq,TQ<TO2S<W!tf0<S<X!w`3BO3S<Y!w+0B!wc&Z!wc,!%dl0<[O1S<\O3S<]!s`3!wf$^!wf,T!wf%_O3S<`!wi3!+i2$<a!wl&!,e@5S<bO2S<cO2S<dO2S<eO2f2Q7IQ<XQ<ef0!s1$YQ<dg03bOS<f!uQ+!w7$fBQ2Bp+04Qf:Q3xO8!sV$]Q<cg03cjS<gQ1=Q!ua%!#ET'W!#ETES!#ET/T!#ETAT!#ET1T!#ETI!,fq'!s0$!#ET$T!#ET'T!#ET,hg03dHS<iQ:r!x-&jO2O1Q1Qg03eRS<kQ6f!{4$!tp'!u=$O2S<lO2S<mO1S<nf>Q27O!$r4$=Q<nO2O6!wv&<ZQ<nO3!#CL%1QQ!sx9!z6$oO2S<pO1S<q!sS$IQ1=f0Q<JO!&&V$Og03f`S<r!v1$!st$1QQ<pQ<O!$&o&=!xu%Q1QO2S<s!&'\%<o!#:x'f0Q<IO!&N'31!$Py@!$~8G4HO3S<tQ6Z!s:&4HQ3oO3S<u!#<lG!s+$<S<!u@%!&,U'Vf0f1O2Q9z!#<~&!s+$<S<wf!#7g%!|u-!#=:-Q<pg03g=S<xQ6f!u|$!$]hd3l!%^d+6f!%^d'!$]p;!$m?$6fO2!$]x1<y!$[r/!|H%!&<X-71Q!&<B5!$Uad8N!%bJd<u!%b?9!srV!%,Z%H!sr4!$WpTg03hQ!w`$a!%mO$<t!$WzG<t!uE0O7O8!%czQ<!+tX'DQ1_Q8P!%cz,!%m>%^O2Q1!&,4$Rg03i4Q1^O1Q1Vf3f4O2S<{!sX%<{!/`|%!#7y'!s+/!{f+!s+$9S<|f0Q5W!{o2fYp+04Qp+04RO6!{{/O4!&5_$!#4L$qQ<PO3eQ<Nf0O6i2P1A!sM$PQ7IQ<`Q<bQ!#8;%^!#8;%<hQ!#6,%:O2S<}O2O1Q<_f>Q2:O!#5Y'_O2S<~O6Q<`!#5Q%<R!#5&/K!#5&&!sX'R!#SC%!sP$<R!tc$Qf0!u3&P!#;K$f<f1g03iQf1Q2BQ2BQ3xf0O5S=0O2i2Q2Hr!s|$Q!s+$0!%Ys0i2R3HDI!sv$Ri2S4HDI!}I%Si2T3Hms!s3$T!s+$Ni2U4__rc!s4$U!sv$Ti2V4Hinv!s4$!$}D%n211100001012!s/$0!#ZM$Ni2W3Hf!t_%W!sSEX2H!/XS$X!sRC!s+$!'^B%n20!sL-123000i2Y1e!u-$Yi2Z4Hsok!s4$Zi2[3Hfb!s3$[i2\3Hv!s3%\i2]5Hpin!uy%]i2^4Hsc!#L`$^i2_4Hsc!vJ%_i2`2I!$>K$`!$><$!&nF&7O!&>Q&!&q-%!&;@'!&dR%!&8},!&97'!&9I'!&br,3wQ!&bm,=1Q!&9Q+=2O3S=3O3S=4O3S=5O3S=6Q!&VJ1=5Q!&Ri1=4Q!&DX1=3Q!&@{1=2Q!&=F-!tF,!%a1$7>Q7=!&=04=1O4eQ!&<x0Q!&<s9=6O3O4S=7eQ=7Q!&<n$!&<^'=1Q7FO3S=8!&;t5=8O4S=9eQ=9Q!&/y$!%Y]$!%J^&Q!%IT%CQ3]O2Q!%?z'3]Q:H!$aY%Q!$aR3!$aG1:eO!vx$:O4S=;eQ=;Q!$a++Q!$a#73wQ!$a#+=<O3S==Q!$_j'=:p+04AQ!$^N$!$]y5Q:pQ:qQ:rQ:vQ:xQ!$L{8!$Lr'=>O3Q:}Q=>Q;2O9S=?Q=8Q3vQ!$IS3!s@$O4S=@!$IS&Q!$IN1!tv%!$II-;9Q=:!$I>/=@!$I>$Q!$EN<Q;AQ;BQ;CQ=?O1S=A!$C;7Q;EQ;FQ=AO!$C#'=BQ!$B_3Q!$BZ0=?!#kN+!$B@6Q;L!tD&C!#iM'!$B6$Q;O!s@&DO!$B1H;QQ!u20=BQ!$?fB!tm/!$?L7!te-!$?L%!t]:!#s|8!$>|[;WO<Q!$=$D;Z!ui5!$:iA!ui/!$:i7!ui-!$:i%!ui4!tL'\Q=A!$8`,=BQ!$8IB!tL/!$8/7!tL-!$8/%!tL2!w/:!$7_Z;aO<Q!$5c>;dQ=A!$3Z,=BQ!$3C?;g!u[0!$1:7!u[-!$1:%!u[4!t:+!$0o>;k!t:0!$-L7!t:-!$-L%!t:0!vm:!$,|Z;oO<Q!$+'>=BQ!$'c?;s!uI0!$%Z7!uI-!$%Z%!uI2!$%Z/;t!sx0!$#77!sx-!$#7%!sx-!vA:!#~gZ;xO<Q!#|nF;z!u/0!#ze4;{!u//!#x\%!u/0!#vl4;}Q<1!sF&S=E!#w?>!#t~1v!s~3!#td2<7!sF&!#ss-=EQ<9Q!#rc7!#rI1<=!se+!#qS6!#q92<?!t\'<AQ<!#dX$!#h09<L!#gqZWf0Q<M!#gD7!#c'02;Q!#bj32EQ!#bXB!#fh'A!#fh5!#a]1!#fN%S=F!#a_Xf0Q<WO<Q<e!tN,Q<E!#c77!,N$%4!,N$$S=G!tX+A!wB$E!xx+!tVTUQ<EQ<FO<S=!,i^$!#bs,AO3S=IQ!#b9-A!#]k$=J!#bs+!,NT/S=KO1S=LO3S=M!s`3:O2S=N!#bs+SO1O1S=OO3S=P!#bs2Cf!su$Q!#bs%X!s5%R!#bv1=SO2S=TO2S=UO2S=VO2f1Q7IQ=HQ=V!#bv$=IQ=UQ!#bq1VfA!#bq%Pf9!#bq'=MQ=T!#QW%=!&Wt0V!#blERQ!#bl-S!#blAS!#bl1S!#blIS!#bl'S!#bl'S!#bl'S!#bl+=WQ!#b\'!#a]9R!{e$1S=Xf=Q27O1S=!+3R$=Q=X!#bT,=JQ=X!#bT'<n!#T%/P!#T%'!#b$2mQ<[Q!#al+lQ!#al-O!#al1<vQ!#_h&U!#_h<mQ!#_c%lQ!#^/&Q<zQ!#W\,!sc-fX!xP$p+04Q!#W\>nQ<\O3eQ<Z!#Uw,7IQ=PQ=S!x~'N!x~&=WQ!#WL%=Of=Q2:O1S=Z!vT'O!vT$=P!vI'_!vI0R!vI,~!tK'_Q<_!tK$^!#WD3;f1Q=0!~}&!#W&%S=[!#W,0!sX$S!s+$!#Vi%!s+$!#Va%!s+$V!#UXGW!sLH!#VLc!tl$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!sp$`f0O1n200212O!sq%2!sz$!s'$i2a2b!sy%a!s+$OQ1aQ5\!&&i$Q1b!s2%1O6i2b4Ein'!sL$bi2c3Es!#WD$ci2d2M!w'%d!#W$'!'U1&1!#Vy$!#sb&!|]$ap!'PZ'!'G7-!sB3!#Wo'2O!'PW-2!'H0+!sX2O!'HK,3O!'PA-!'HK&5dQ5e!$AJI;!#9,%9Q2!#}V]:!'Gw/p+048!tp&8!}T$+048!'GZN7!~:/!$A@<8!$A@>=!#}LL!'GZ0!'L@2!#Z:%!#Yv&7!#8;%9!#8;E5!#8;/6!#8;A6!#8;16!#8;I!+^;'!s0$!#8;$6!#8;'6!#8;,\O3S=]!#^Y,!#^5$EQ!'Ci&=^Q6WO3S=_!&w%+7!'A^/!t;$!s0'!&w%+!sB,!#pR'!s9$7!&w%>!sH$!x3$!|r$!#7f&!'@-'6!&w%-!s8-!sn'!&w%&!sn'p!&w%V!z5&!#=\+:!xGF6!xG07!xGB7!xG27!xGJ7!xG+7!xG+7!xG+7!xG-`!%zC$=a!';K-!&y=8=`!';7'!w\$!&y=07Q=\!';1%=b!{a&=]Q!y-$!%VR^!#wt@3Q!&^n/!%P\G6sQ4c!s[,!%wHGRQ1Yf!&4:%!$+O%f!yG$!#3&'8!yf/f6!#?@1!&|/$=\Q6G!':y$=\!vk%!va4=^!va$c!va,!':y17!':y/!|H$!#?x'9!':y/!{Z$!':\&6}Q!'6[,!';X/p+03cO!'6[9!|Y0!s8-!s}&77Q!'0F78O1f:!t#%4!|eY=a!'0FD=`!'0F>!zQ%K!vn$d!vn-!'0F07!'0F/!'\e/!'>i+!sB,!#4T'!}W'!'0FA!#4T8a!vy4ap!#4T;!sn'p+040!#4TZ=a!'0FD=`!'0F>!vm%N!vm$e!vm-!'0F07!'0F/6O!'`;,f:!'0F/!vm1b!vmDb!vm=b!vm4b!vm=b!vm,3o!vm_M!vmFP!vmBQ!vm$f!vm-!'0F4=\!'0F$=g!s4'MO2S=h!su6SO4eQ!'0A$=]O2S=i!#rG8!sT$!#rG+_!#rG$jeQ=jQ!'0718Q=`O3S=kQ!'07L=^Q!'/|,=lO3S=m!#s-08Q=`Q=mO4S=neQ=nQ!'/w1;!'/w$=o!'/w=;!'/w$=p!'/w$=q!sG66O2S=r!'-l$=s!sG6=O2S=t!'/w$=u!sG6BO2S=v!'/w$=w!sG6FO2S=x!t1&y!sG5!#W|$z!'/w%7!#rz${!&>m$=|O2S=}O2S=~O2S>0O2S>1O2fRQ7IQ=qQ>1fN!s1$sQ>0fJ!s1$uQ=~fF!s1$wQ=}fB!s1$yQ=|fA!s1${!'/w%4!'/w=!vx$Q!'7/%!',n3=p!sD,!',f4=r!sD-!',Q$>2!sG0t!sG-!',I3=v!sD-!',A3=xQ!ss2z!sU-!',9;>3eQ>3eQ7eQ5q!w?%7hO3S>4eS>5Q>!&ff$pQ1_Q!'#D48O2S>6!'#D%8!&h0$>7O2S>8!sQ/!#=x%!'0B$>9Q!&j}'9!&}M&>:O2S>;!t4$!&~e6!sa&<Q!&a_'!sa,=O2S>>!s[1b!s[-?!#K1+!s[,@O2S>A!yc%>BO2S>CO2S>DO2S>EO2S>F!&~eF1O!&a@7<Q!&|L1!sN2!&|I'>!zL$!&|I,Q8AQ!&xS2!&d'9DQ8Ef0Q!&u>,!&co7>8Q>E!s/$6Q>7!{D'!sh$IQ!&pD7:f=p+045!&pD6>;Q>D!s/$9Q>:!v621!'+[-!&pD,;!&deF7x!sT@!&n-'>!':Z$!&n-+Q8OQ!&kR4=!t;9RQ!&h|4=!vU8>Q>!~~$><Q>=!u_6a!u_1a!u1-3!u_A~!sT@!tM&AQ!%zG$>?Q>@!tM6b!tM1b!sw-2!tM@8!sTAO!&h^@Q8TQ6m!&fP$>G!#IO$>G!&f#96m!&fP$>!+8a%>H!sO>!}G$!+8;%>I!&e,96m!&fP$>J!sO&J!sO>IO2S>K!sO&K!sO>LO2S>L!sO&L!sO>OO2S>M!sO&M!&fP;>NeQ>NeQ8^Q6mQ8hO2S>OeS>PQ>OQ!&cy:!&joC!&cy&>Q!tO&Q!&[[%S>RpB!&cq?!t&F!&cq,>S!t/&S!&a[&>T!t/%S>U!t2_!&ci$>!&lw%>V!t,+W!t,'X!t,^!&ci%>!&l[%>Y!t,+Z!t,'[!#8>%\O2S>]O2Q1DQ!&cd';!&bB%>R!&bi,>UQ>!&bi&!tM+!sM%T!sM/XQ>\Q!&c_-!sM+W!sM/[Q!&c_1!sM+Z!&c_CQ8|Q8U!&aQ&>!'%S$Q>^!&aQCU!&aQ/>_!s_&_!&`uCU!&aQ&>`!sZ&`!sZF!&aQ%>a!sZ&a!&aQ;>beQ>beQ94Q7\Q97O2S>ceS>dQ>cQ7I!&\<+<Q8UQ9?O4S>eQ!&\U-!s?%EO4S>f!$:r$7IQ9HQ!&[j&Q9JQ9KQ!'<x6Q9OQ9QQ!':R3!uD+!&VM%U!#[0$>g!&VM0>g!&VM,>hO2eQ9U!t\$!&VH,9V!%w]+!ty%!&V#&U!&V#7>eeS>i!y@$f!#8N%!&3\$!%yY4<Q!&3I/>jO!&3I&:NQ:P!&QG+!'tm1!sz$JQ>jQ!&/c-<!&/c-Q:RQ:S!vS9:UQ:V!vS2!&'g%!&'A$Kf1Q!&$N$!&CK4>!&CK%>kO!#l=$SQ2lQ>!01;$!%|pQ!wI%5KO2S>lO2Q>hO!%|{9<Q1QQ>lO1Q!%|k:!wa%!%|k,!%|]-!sC$!%|O'U!%|O7>fe!$At3<!&wo%!$At$:fO3S>mO4S>neQ>n!$Ai:3wQ:kO3S>o!$AV+>mp+04?Q95Q5lQ96!$AV/=!$AV/!%rC%uQ!%r,+>p!$Ai2:{!$AV$:{!$AV$>qQ=m!$AV7!s@$O4S>rO!$AV9!tv%!%cy495O2S>sQ>m!$Aa/>r!$AaG8}Q;CQ>qO1S>t!$Aa>>tO!$Aa'>u!#Lf%!%Xt'!,A7%S>v!$5d;>Q8}Q>qO!%5=5!,Cz%4!,Cz$S>w!$'g'!$=`&8}Q;L!tu&x!$3'&8}!s[%;O!s@&y!$B:I!#j'$A!#j'%:n!#hj$:o!#h@$>zQ!v%0!ud5C!ud'{!ud<?Q>z!ud:A!$H>,O5S>|!ud4>zQ!u\,>z!sv&y!$C1M!$5W%T!%7m$>!#ON$!#uOPBf0!#uG%@!#FE%@O!$scC?!#u4H!/p}9;!$-^1!#:[&~O!$DhBQ!wy4!$GSB!wb-!$GS8!wH,!$GS&!wH4!ye0D!#pjE@Q!#pj-A!#pjAA!#pj1A!#pjI!/qJ'!s0$!#A[$A!#CG'A!#pj+?0Q>t!$Fq,!{P+!#y`'!,Ea%S?1!vl<BQ?0!{P:!,HL%4!,HL$S?2!w-+!$GJ&?0!w--?!sS&!w-2!#~,I!/sP%4!$7t$S?3!{b%?4!{bVF!{b+!wB'D!{bE!/s`H!sp$!#}p;If1O2S?5!{n8?6O!$IO<\Q>t!$IO,!#4c+eQ?5O3S?7!x0<E!{$&G!{$FC!{$0D!{$BD!{$2D!{$JD!{$+D!{$+D!{$+D!{$-8!z9/?3!yw+!$Kf&?8!yw/8!ue%!yw4!vQ2!%Uq&!,H[%S?9!vZ<FQ;d!{d:!,KF%4!,KF$S?:!tk+!$L?'d!#3l-!sv&!tk0!{bJ!/ub%4!/ub$S?;!{b&<!{bVJ!{b+H!w|&H!{bE!/urH4!/ur>4!/ur;S?=O!$NA;!w|,qQ;iO3S?>!ws<I!{O&K!{OFG!{O0H!{OBH!{O2H!{OJH!{O+H!{O+H!{O+H!{O-?!{O0!$K3+!$PX&??!{O/?!ue%!yb2!v%-J!v%&L!v%FH!v%0I!v%BI!v%2I!v%J!/wG'!s0$!v%%I!v%+I!v%-@!}#:L!{l&!16h$S?A!vC+!$R{&?@!vC/@!sS%!vC-!|}J!/xZ%4!/xZ$S?B!|}&C!|}VN!|}+L!vO&L!|}E!/xjH4!/xj>4!/xj;S?DO!$T}ALQ;t!zN0B!w1+!%Pd0O!yuFK!yu0L!yuBL!yu2L!yuJL!yu+L!yu+L!yu+L!yu-E!y:/Ep!xV$!y:0!x}3P!x}&N!x}&F!v'+=!%L-$!sC%!%5|1M!x&$!s|'S?G!$Wd1!sm0!#8~%z!%Mt&?HQ;NQ;z!t$%>p!tl3!$YV,>!tR,O!tR3N!tR0!$X8-?G!$X8<!$Xx+!%K[$p+04Q!t%$8O3S?I!su+!$XH6!$Z3,!%J[%!va%:KQ!%S+,Q!%F;cRp!$|_&P!uc&PO1Q5L!vP%!%CtVRQ?I!}a&!sy-!}a$!$ZM==G!$DhZU!~x+!#vd&S!~x<=L!~b2=O!~V5=!#Mu7O!$Z^I;Q!$ZJYT!u>+R!u>&R!u>,!%<d-!%<Z-!16S/S?JO1S?K!uZ/!%<M-RO1O1S?L!ui2!%<A'W!#G|$MO!%A/B!ts%:KQ<@O3S?NQ!$\='!$`?,AQ23Q?N!}#+!v/TSQ?N!v0&!u8'Q!v0%S?OQ1_Q!$[|-!$[r-P!v31PO1S?QO3S?!+4s,!$[h-Q!v6%SO3S?T!v90!$[_'V!%?T5?UO2S?VO2S?WO2S?X!$[\&?OQ?X!$[\'?W!$[\2T!$[\'N!$[\,?RQ?V!$[\8T!#8mEP!#8m/Q!#8mAQ!#8m1Q!#8mI!0'['!s0$!#8m$Q!#8m'Q!#8m,Y!$[\CPO2S?ZO2S?[O1S?\Q!$[['?\!$[[0?\O!%?1CQO2S?]O2S?^O1S?!$X_/=LO!$\&9?^Q?J!$\&+?!%>T$!$\&%=!%1d&!$\&5!%Fc/!#hJ/?^!$\&%?]!$\&:!sc-f!zp$Np+04O!$\&=?_Q?K!$\&6?TQ?U!$\&2?Y!$\&&?SQ!$[{'?SO2S?`O6Q?T!vl&?L!vE0!$^j&!%4L&?LO!%4L&?LQ?L!$\-3!$[k~!$[k~!$[k^Q1!$Yf&5O!$@b&!$U=-!$R|-=^Q=5O3S?aQ!$Lz1=5Q!$IQ1=4Q!$Es1=3Q!$B>1=2Q!$>a-!%1a2=hQ=g!$Jh51O4eQ!$>@H?aO3O4S?beQ?b!$>@%!$>0'=1Q=lO3S?c!$=Y5?cO4S?deQ?dQ!$6e$!$#E$!#v;'>eQ3]Q>iQ1O!#nU=eO3S?eO4S?feQ?f!#nU==<O3S?g!#nU+?ep!#nUK!#nL$!%123!%1%&Q:}!s3'!#nQ$?hQ?c!#nQ7!s@$O4S?i!#nQ:!tr%!#nQ->sQ?e!#nF/?i!#nFM?hO1S?j!#nF>?jO!#nF'?kQ!#n/B?h!#Kk'!#mm;!tD%l!#mm5!s@%mO!#mmH>zQ!u20?kQ!#m8B!tm/!#lv7!te,!#lv&!t]:!#Qq8!#lhZp+04@O<Q!#kAG!uk3!#kAB!uk-!#kA8!uk,!#kA&!uk4!tL&?0Q?j!#i8,?kQ!#hyB!tL-!#h_8!tL,!#h_&!tL2!w19!#h7Zp+04DO<Q!#f\A?j!#f\,?kQ!#fN??8!u]0!#dE7!u]-!#dE%!u]4!t:+!#d-A!t:/!#cl7!x?-!s\&!t:0!vo:!#cDYp+04HO<Q!#al>?kQ!#a^???!uK0!#_U7!v_-!#_U%!uK2!#_U/?@!sx0!#]27!sx-!#]2%!sx-!vC:!#\bYp+04LO<Q!#[2I!u1/!#[24?E!u1/!#Y%%!u10!#Wx4;}p!#Y%'O3S?n!#XM>!#X=0!$&P'!#XB?p!&4='!#X$1n!#X$Ip+!&#y&!#WrIp+!&,0&O3!%18?;!#UiZT!td%R!#UZ7!#R~02;Q!#Ro32EQ!#RcB!#UZ'@!#UZ6!#Rc0!%pb^S!v~&O<Q?X!tM,!w:%!#S|+!wW-!w#&Q!tB]!#[Y,O<S?o!si$!%1#,@O3S?p!va,1Jf@!$X%$?qQ!#T3'!0XX3S?r!sZ3:O2S?sQ!#T7'P!#T7$tO3S?u!wY1F!#T7%!0Xk5S?vO2S?wO2S?xO2S?y!}P$7IQ?oQ?y!{s%7IQ?pQ?x!#T:2Sf@!#T:%Mf8!#T:+rQ?w!#Ml%!uK%!#T:'S!#T:EO!#T:/P!#T:AP!#T:1P!#T:IP!#T:'P!#T:'P!#T:'P!#T:,z!#T:CO!{C$1S?{f<!%lC-?{!#T8,?qQ?{!#T8'?\!#PJ-?K!#Si;[Q?P!#Si,Z!#Si-?J!#Si<R!#Si<[!#Si&Z!#Si:!sc-fU!xM$!xv$!#Si>\Q?QO3eQ=J!#Si1uQ?v!x{'s!#7r&z!#Si'tf<!%a;-?t!vQ$?u!vF'S!vF0!#W1+?`!tH'SQ?S!tH$N!%0j3:!%0j5!#Sz5!%0a~!%0a~!%0a\!sO$!%0[%!sU$d!sUL!#tmI3!#PH%!%Fx$!#tj%|!#6OU2!,^C6!,`Q'!,`9+!%|}$0!&#++!s@$!&%p+!s9$!,^K1?}O1S?~Q1aQ?}!#W+$_Q?}Q?~O2Q?}!%/YM3o!#v+H0!#v+>5!#v+;@0!#Ax6!%3'9!w,]5!tq'<Q!t@:i2e3Ww!%6R$ei2f3C8!y4%fi2g4C17!#3r$gi2h5C593!s5%hi2i5C5928!s5$ii2j2H!s^%j!s+$=i2k3P26!t6$ki2l3P25!s3$l!|FB=i2m3P24!s3$m!sSEn3P2!#3J$n!sSEo2P!uq%o!}N7!sR1p2P!%r<$p!sR?!ub%q2UW!s2$qi2r3UPV!s3$ri2s3UHD!s3$si2t2UO!s2$ti2u3MZm!s3$ui2v1!#4`$vi2w3MH!s>%w!s9'x3MP!s9%x!s9'y3MW!s9%y!s9'z3_H9!t~$zi2{3HG!%m^${i2|3_H!u@%|!ulE}3_H!%'h$}!sSE~3_H!xQ%~!sSD303_H!xq$30!sSC!sF+0!ss;13_H!y9$31!sSE23_H!y9$32!sSE33_H!y:$33!sSE43_H1!sS$4!uwE53_H!s3$35!sSE62_H!sR$6!z<D373HflpB2137i384RODP!s4$8i394RODS!s4$9!s:%!s2%i3:3HIN!t0$:i3;4HOUT!s4$;!ulE<5Hstrm!sU$<!uAE=3HPB!sS$=!sSE>3HHD!sS$>!sSE?3HPV!sS$?!sSE@2HW!sR$@!sREA2HS!sR$A!sREB3Hsp!sS$B!sS=i3C2RF!wB$Ci3D2Ch!s2$Di3E2Cp!s2$Ei3F2C!~T$3Fi3G3Hol!s}$Gi3H3Hao!s3$H!weEI4Eout!sT$I!sTEJ3Ein!sS$J!ubEK2Lh!sR$K!sREL2L!v5%L!sREM2Lw!sR$M!{TEN4HGOT!vE$Ni3O3HR!s3%Oi3P2HC!sm$P!s+$2i3Q2MF!s2$Q!tSC!sL$3!sLH!~JFR3HR!tY%R!sSC!wiC!sl$5!sLH6!x]ES2Zs!sR$S!sxHD!v/HE!sLHF!xJC!v{%i3T2M!x/%T!w/EU2M!}`%U!tRH!#6xEV3Hpb!sS$V!syH6!syEW3Har!sS$W!sSEX3Hsc!sS$!#K%?!{s%Y4El!,Xq$3Yi3Z3Eh!s3%Z!xxE[3Ew!sS%[!sS=i3\3HS!#<'$\i3]3HRZ!s3$]!t/E^2H!#8E$^!u>+0!u>;_3Hs!t[%_i3`3H!#4A%`i3a3Hm!#4{$ai3b3Hh!#<^$bi3c3Hh!t;$3ci3d3P18!s3$di3e3HRG!s3$!$q+$Ri3f1!#4g$fi3g1X!s1$g!sB$Bi3h2m!s{%hi3i4reg!tX%io").
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4f4: have = MIN(have, avail_in); have == 0 ? +0x5f4 : the inlined read_buf: avail_in -= have,
   memcpy(window + strstart, next_in, have) ret +0x538 (s1 = strm, s2 = have, s3 = have (zext), s4 = window + strstart) *)
(* ------------------------------------------------------------------ *)

Definition m3_have (X : deflate_state) (h : Z) : Z := if cs_avail_in (ds_strm X) <? h then cs_avail_in (ds_strm X) else h.

Lemma m3_zero : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> 0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> m3_have X h = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r [9; 10; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P18 Hh Hai Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  Local Ltac m3z_run dirs h X :=
    run 8%nat dirs [RVal (EVar 35); RVal (EVar 36)] [(18, EVar 34%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [h; strm; cs_avail_in (ds_strm X)] X.
  Local Ltac m3z_fin HRG Hms HR Hfr :=
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3Z" g end; fail ].
  destruct (Z.ltb_spec h (cs_avail_in (ds_strm X))) as [T|T].
  - (* h < avail_in: have = h = 0 *)
    replace (m3_have X h) with h in Hz by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3z_run [true; true] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3A" g; fail] end.
    m3z_fin HRG Hms HR Hfr.
  - (* avail_in <= h: have = avail_in = 0 *)
    replace (m3_have X h) with (cs_avail_in (ds_strm X)) in Hz by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3z_run [false; true] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3B" g; fail] end.
    m3z_fin HRG Hms HR Hfr.
Qed.

Lemma m3_rd : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> getr regs 11 = zw (ds_strstart X) -> 0 <= h < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X < 2 ^ 31 -> ds_strstart X + m3_have X h <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + m3_have X h <= arr_len (cs_input (ds_strm X)) ->
  m3_have X h <> 0 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - m3_have X h)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 18 = zw (m3_have X h) /\ getr R 19 = zw (m3_have X h)
    /\ getr R 20 = zw (W + ds_strstart X) /\ getr R 10 = zw (W + ds_strstart X)
    /\ getr R 11 = zw (INP + cs_next_in (ds_strm X)) /\ getr R 12 = zw (m3_have X h)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5ac)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P18 P11 Hh Hai Hss Hsh Hni Hnl Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  Local Ltac m3r_run dirs h X :=
    run 20%nat dirs [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] [(18, EVar 34%nat); (11, EVar 35%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 63)]
      [h; ds_strstart X; strm; cs_avail_in (ds_strm X); W; INP + cs_next_in (ds_strm X)] X.
  Local Ltac m3r_fin HRG Hms HR Hfr :=
    first [ solve [ ex2; split; [exact Hms|]; split; [first [the_DI | eq_DI; f_equal; f_equal; lia]|]; split; [hregs_via HRG Hfr|];
                    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3R" g end; fail ].
  destruct (Z.ltb_spec h (cs_avail_in (ds_strm X))) as [T|T].
  - (* h < avail_in: have = h *)
    replace (m3_have X h) with h in * by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3r_run [true; false] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3C" g; fail] end.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      try (rewrite (DeflStored6p_2b.le4_eqm v (cs_avail_in (ds_strm X) - h)) in Hms
             by (rewrite ?szwrap_mod; rewrite ?Zminus_mod_idemp_l; rewrite <- ?Zminus_mod; try reflexivity;
                 apply szwrap_eqm'; lia))
    end.
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                  (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - h)) 8 4%nat (cs_avail_in (ds_strm X) - h) HDI
                  (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) (cs_avail_in (ds_strm X) - h) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa.
    m3r_fin HRG Hms HR Hfr.
  - (* avail_in <= h: have = avail_in *)
    replace (m3_have X h) with (cs_avail_in (ds_strm X)) in * by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3r_run [false; false] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3D" g; fail] end.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      first [ pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                            (cset_avail_in (ds_strm X) v) 8 4%nat v HDI
                            (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) v Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                            ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa
            | idtac "STORE-M3D" v; fail ]
    end.
    m3r_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x538 (the window copy returned): wrap (state->wrap) == 1 ? adler32(strm->adler, window + strstart, have) ret +0x560
   : +0x5b4 (wrap 0; wrap 2, the crc32 branch +0x5a0, is outside the walk) *)
(* ------------------------------------------------------------------ *)

Definition m6_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrP.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! (AddrP.f_deflate_stored + 0x5d8)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word).

(*         (E14c-P): and wrap 2: `beq wrap, 2` taken, to the crc32 branch at +0x5a0 (a stop of dsCp) *)
Lemma m6_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 20 = zw buf -> getr regs 18 = zw n ->
  0 <= ds_wrap X <= 2 -> 0 <= buf < 2 ^ 63 -> 0 < n < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5ac)) : word) m s6p_rom) (mkst R (m6_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 20 = zw buf /\ getr R 18 = zw n
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P20 P18 Hw Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) C56. zs_cell Zs (@zsl_adler) C96a. pose proof (ds6p_wrap _ _ _ _ Hsc) as C48.
  unfold m6_pc.
  Local Ltac m6_run dirs rds buf n X :=
    run 12%nat dirs rds [(9, EVar 34%nat); (20, EVar 35%nat); (18, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 3); (38%nat, 2 ^ 64)]
      [strm; buf; n; ds_wrap X; cs_adler (ds_strm X)] X.
  Local Ltac m6_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]);
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_wrap X) 1) as [T|T]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [T2|T2]].
  - m6_run [false; false] [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)] buf n X. m6_fin HRG Hms HR Hfr.
  - m6_run [true] [RVal (EVar 32); RVal (EVar 37)] buf n X. m6_fin HRG Hms HR Hfr.
  - m6_run [false; true] [RVal (EVar 32); RVal (EVar 37)] buf n X. m6_fin HRG Hms HR Hfr.
Qed.

(*         (E14c-P): +0x5a0: a0 := strm->adler, a1 := window + strstart, a2 := have, jal crc32 (ra := +0x5b0) *)
Lemma m6c_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 20 = zw buf -> getr regs 18 = zw n ->
  0 <= buf < 2 ^ 63 -> 0 < n < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5d8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_crc32) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 20 = zw buf /\ getr R 18 = zw n
    /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P20 P18 Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) C96a.
  run 6%nat NoDirs [RVal (EVar 37)] [(9, EVar 34%nat); (20, EVar 35%nat); (18, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64)]
    [strm; buf; n; cs_adler (ds_strm X)] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x560 (adler32 returned): j +0x5b0; +0x5b0: strm->adler := a0; on to +0x5b4 *)
(* ------------------------------------------------------------------ *)

Lemma m7_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  run 3%nat NoDirs NoReads NoPins (@nil (nat * Z)) (@nil Z) X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma m8_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X A HDI HRG P9 P10 HA. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(9, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler DPImg.psegs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x5b4: next_in += have, total_in += have (the rest of read_buf), strstart += have,
   insert += MIN(have, w_size - insert); on to +0x5f4 (a1 = strstart) *)
(* ------------------------------------------------------------------ *)

Definition m9_st (X : deflate_state) (n : Z) : deflate_state :=
  set_insert (set_strstart (set_strm X (DeflStored6p_2b.rb_io (ds_strm X) n)) (ds_strstart X + n)) (e5_ins X n).

Lemma m9_blk : forall regs m1 m X n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 19 = zw n -> getr regs 18 = zw n -> 0 < n < 2 ^ 31 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  0 <= ds_strstart X -> ds_strstart X + n < 2 ^ 31 -> 0 <= ds_insert X <= 2 * ws ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) M s6p_rom)
    /\ DI m1 M (m9_st X n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 11 = zw (ds_strstart X + n)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X n HDI HRG P9 P19 P18 Hn Hni Hnl Hti Hss Hsn Hin. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6p_insert _ _ _ _ Hsc) as C5932. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  unfold m9_st, DeflStored6p_4.e5_ins, MIN.
  Local Ltac m9_run d X n :=
    run 18%nat [d] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
      [(9, EVar 34%nat); (19, EVar 35%nat); (18, EVar 35%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 31)]
      [strm; n; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X); ds_strstart X; ws; ds_insert X] X.
  Local Ltac m9_fin HRG Hms HR Hfr X n m1 m HDI Zs :=
    replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia);
    replace (INP + cs_next_in (ds_strm X) + n) with (INP + (cs_next_in (ds_strm X) + n)) in Hms by lia;
    rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + n) (wrap64 (cs_total_in (ds_strm X) + n))) in Hms
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity);
    let HDI1 := fresh "HDI1" in let HDI2 := fresh "HDI2" in let Zs1 := fresh "Zs1" in
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + n))
                  0 8%nat (INP + (cs_next_in (ds_strm X) + n)) HDI
                  (zsl_upd_next_in DPImg.psegs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + n) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1;
    pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _);
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 _ _ (DeflStored6p_2b.rb_io (ds_strm X) n)
                  16 8%nat (wrap64 (cs_total_in (ds_strm X) + n)) HDI1
                  (zsl_upd_total_in DPImg.psegs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + n)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2;
    rewrite DeflStored6p_2b.ss_ss in HDI2; clear HDI1 HDI;
    clear_aparts; fwd6 [DeflStored6p_4.S4Strstart; DeflStored6p_4.S4Insert];
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M9" g end; fail ].
  destruct (Z.le_gt_cases (ds_insert X) ws) as [I0|I0].
  2: { (* insert > w_size: w_size - insert < 0, the count stays *)
    assert (Ew : wrap32 (ws - ds_insert X) = ws - ds_insert X + 2 ^ 32)
      by (rewrite wrap32_mod; symmetry; apply (Z.mod_unique _ _ (-1)); lia).
    rewrite Ew. replace (ws - ds_insert X + 2 ^ 32 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    m9_run true X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
      first [ rewrite (szwrap_small 32) by lia;
              rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
            | rewrite ?Z.mod_small by lia; lia
            | idtac "SIDE-M9C" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs. }
  rewrite wrap32_mod, (Z.mod_small (ws - ds_insert X)) by lia.
  destruct (Z.ltb_spec n (ws - ds_insert X)) as [T|T].
  - replace (ws - ds_insert X <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    m9_run true X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                              | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M9A" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs.
  - replace (if ws - ds_insert X <? n then ws - ds_insert X else n) with (ws - ds_insert X)
      by (destruct (Z.ltb_spec (ws - ds_insert X) n); lia).
    m9_run false X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                              | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M9B" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x62c (1.4): a6 = flush (SP+24); high_water < strstart ? high_water := strstart; on to +0x644 (a0 = strstart) *)
(* ------------------------------------------------------------------ *)

Lemma m5_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) M s6p_rom)
    /\ DI m1 M (e9_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X) /\ getr R 16 = zw flush
    /\ (forall r : reg, reg_in r [10; 12; 16]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG P11 Hhw Hss. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5944.
  unfold DeflStored6p_4.e9_st. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T].
  - run 8%nat [false] [RVal (EVar 35); RVal (EVar 36)] [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M5A" g; fail] end.
    clear_aparts. fwd6 [DeflStored6p_4.S4HighWater].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5A" g end; fail ].
  - run 8%nat [true] [RVal (EVar 35); RVal (EVar 36)] [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M5B" g; fail] end.
    first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5B" g end; fail ].
Qed.

End Walk.
End FXG.
