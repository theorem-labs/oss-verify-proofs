(*         (Part D, unit E, E9d,           ): FULL_FLUSH's CLEAR_HASH in deflate() at the state's hash_size, on the set-16
   UBSan image (            's              , item 4). Defl6u_4b's bd_b / call_ms take hash_size = 32768 (memLevel 8);
   these take any hash_size in DWF's 1 .. 65536:
   - [bd_bg]: +0xf98 (flush = 3) reads hash_size and head, stores head[hash_size - 1] = 0 (with the UBSan pointer and
     alignment checks) and calls memset(head, 0, 2 * (hash_size - 1)); the address is head + ((hash_size - 1) << 32 >> 31)
     ([addr_hs]).
   - [call_msg]: the memset call, as Defl6u_4b.call_ms. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Defl6u_4b.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_3 () := KReplay.lz_vm "#%?oC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6U9DeflKit6u2DI!spe6uApi8DEFL_K6u!svj9!sv$FR!swb8!sw%_15HREGS!x$25Logic2eq!xB/!zB4Z00!z`>Z02!s|83and00C9!u3U2E17BitsLib2BR!uu`6Segs6u8s6u_segs!yMkFdC56Stdlib6ZArith6BinInt1Z3mulC!{es>ds_lit_bufsize!u=kRZ!txt9ds_window!t%t7ds_prev!t#xhead!t#xstrm!w+y_!xy[!t%@<ds_hash!t+$!#369x00I8!tFU6CatSim6msteps00C!sjV8PropExec4mkstK!#:KC!#;`,!u9-4True01!#3bf7s6u_ro!xRu8set!zUl6ZIface7arr_set!#4l<sub!#8;?1!w{agetr!#8bY:SymEx2Expr2zw!skZ8DSLayout6p!vz%!v#<add!#@v;4bool!#:{[9!u?%Tac6reg_inK!t6<list!#C>-!sF81K!tvA2!#<sa6BR_out!w8c;dsl_scalars!src:dsl_arrays!|+g9TreeM!s0$tree_len!tqd9dsl_pendA!spZ6MemRel9!s7$!wG^!sn&6mapped!uMc8dsl_SIZE!soc=p!v<$ing_bufC!#Dq7notK!#K2B2!v5a5cell!x[d8p!#A'%!t}<3na!~$?!sE$1!#88rlen!sysget!#6yeprev!sm[Z!#3V&z!#3Vl6p!#C-$!tab9zsl_input!#?@_<DeflBlkApi6u:zsl_outA!#PifKit6u6RZmisc!stj3CST!udm5rod!u_l3GDo!{fn3arr!#Cltcs!yH&!#?p:6of_natC!#5_;length!tht:cs_out_!#N0v<cs_avai!{@$!up<2le!#8f76eq_ind!y<j<region_facts!#D><pow!tw>t!#3Ab6zp!#BC^!sm'5zp_in!v8j9dsh_flush!swj8!#?j$_iC4!vh&9micromega;ZifyClasses;rew_iff!z:$!xp2Peano2lt!siB5mkrelI!#<^?0!x?34Znat5Nat2Z6inj_lt!#PL72eq01I!tN5:ZM!tY,!sw$!vI$!#d_=!#I7$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKin!#M%=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#NRA1!sxA=!sx0C!xo<4find!#8h;3fs!#9,,5Lists7ListDef3nth!x;=pro!#f;Y3D6S@!#=h,_free3ZRFK!t;A1!u<=sndC!#[-?;bv_unsigne!#8ce6uApi5dpu_S!ssj8dpu!#a>[!sv66dpu!#84g!st,za!#Fzdp_zalloc!tfpf!tfc8zp_zfre!#jS`!#pV'9frame_img!#dJ8or!#tKa!#G5/6zrh_S8!#DJ<modulo!t?m9zrh!zi$8!szm7zrh_PB1!sxm5zrh_O!#4M_Slow6_1_free6wf_hsz!tn`4DS6u>ds6u!#j\+!#W@`4cell!tbe9!tb%!#gnY!zU>HD!y9rHD!#Xn,!#:L06Forall02I!vqZ!#eI$8sideco!#z7]!so+c_deno!#H~Z!#g%+3mkE!#;A<app!t0d6NoVa!#]y[!sn,2F!#igd3F0'K!x1j1K!$01?5Instr;branch_!sX$2!tIZ!#n8,4e!#EO$!u:j5!t`k2!v'T!tIl3!sok:!sok;!sok9!#ua?3!w:T1!tgk8!sok=C!sod2!#mk[!#;/%<cell_read_!#]}3!#B4$8!#[7$_r!#T_=9is_nonneg!#ME59SatDivModCZ_mod!sP&!sW'!#B=:>pow_po!t#'!#Cx7!$#1$0!sj<:pow!sf&!#U=?2!#RND2!#RNH1!tZ<9mod_small!#Y4A9and_morph!sOB6eq_if!#qu88!#Z`$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#[^Dapp!#Y'E8!sJF5!wWI3!xIE7!$&5_3rdn!#v#C1!$E%:?!s<26BvBase=bytes_le_to_ZK!#WV?!#^,/!zeE5Psatz06!sOK5!sOK7!sOK2!uFN1!}n@3!y>F!xoF!sIF5!#5/Bdiv!#5/I3div!uxN3!so<4lxor!t5=ltb!v=F7!#6W75False00!#3b75proj2!#Rv<ltb_ge!vrE4!siAltC<!}NU!#V41w_33FXG4Walk7addr_hs!s}seven_hd!#MVB1!#Le`9scs!#Lfi=!t`%_of_rev!#k,73and!u$\!t8,7pins_okI!#Aii0!#Aievv!uMd8vb_go!#O?f8f!spk7rg!sp$!#TT`6!#w7$00K!smh!{Zb7flat_ok!sla6sok_ok!#3t;7add_0_r!#=:J>Riscv!sE+8store!t/?6to_na!}ne>symex_!t>'!#7`2!#wD%e!#vZEe!#C0A7!#xS%!{Fe!zT&!{Fe;!us&ou!$#df6u_4b5dfC4b!{Pa9sym!$]o%1!}1bsentry!}1d!sm&!t\b!uN-!#`>a3run!xle!uK$!t_%!$^,=N00!#t]@5bv_eq!#4Daregs!#4De_reg!#8Fechang!#U^[!so-sr_pi!$Gc[!uM&5sr_id!v9binv!v~d4s_pc!sia9mem!#BQ_!v2+_log!#PtV7CatExec6wbytes!#PTRZ_to_le_!sc&!|#?4BvWf!$31i:DI_s!$XN$!$1:9x!$Z^a!#xa+HREGS_via!#]S;tra!{;c6s!$Gc^!|q,:!$V2$_sub!uuW!$@j98arr_fi!#t_a8Callee6u;memset_clob!zrW5Hoare;ret_ok_even!$vN@3Sem7reg!w$^7MemFill6fill!#5a[!sl'5ms_bb!skb<same_outsid!#z'Z:FillWinMemF!su/!sH%_out!#U7E6!{a[!#gG$:in_frange!$q7j8apart_ij!v4e5!sq$!snW!$5A7:zr_!#L#$!$]0g!$G\/>ds!$Y&/!urY!$RS'A!$_w,!sE%!xUa<disj!xWh<!$'h'u_8B!$`v$!zo,6u!tva?cell!sv-!stb!sn+!#8t`!st%@!st,weake!$IAj5in_F!#Lbj>!v_$2_!#6$$!$>e[=!sw$_5b!|G$@!#9x&_head_eq!#g1J4!#a\=3Pol!$_=o<!$_=%!#;r$!}7Z!$:9&Az!}7j!$;3,!$et&!#4&r9!$Ud$!$]qb:TreesRod6uAtrees_rod_clear!$[=a!$3V/;got6u!s~%!vr[!tx'E!tv2!wp&!u|j3R6u!#j@<1!~]j;got!sD%!$_Ck;rom!syh!#Dc'8IMG6U_LO!supHI!ugj6GD_img!#77mGD!tik!ss$o!#ACdAcell_!#DV-".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.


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
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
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
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Defl6u_3.hdr_st_eq.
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

(* the walk's form of 2 * (hash_size - 1): addi -1 ; slli 32 ; srli 31 *)
Lemma addr_hs : forall h, 1 <= h <= 65536 -> (h * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.mod_small by lia.
  replace (h * 2 ^ 32 + -4294967296) with (2 * (h - 1) * 2 ^ 31) by lia.
  apply Z.div_mul. lia.
Qed.

Lemma even_hd : forall a k, a mod 2 = 0 -> (a + 2 * k) mod 2 ^ 1 = 0.
Proof.
  intros a k Ha. change (2 ^ 1) with 2. replace (a + 2 * k) with (a + k * 2) by lia.
  rewrite Z.mod_add by lia. exact Ha.
Qed.

(* the side goals of the CLEAR_HASH run see the address as head + 2 * (hash_size - 1) *)
Local Ltac side_hs :=
  try rewrite (addr_hs hs) by lia;
  try solve [apply even_hd; assumption];
  side_closer.

Local Ltac run4h pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs Defl6u_4b.dfC4b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_hs
  end.

(* ===== +0xf98 (FULL_FLUSH): head[hash_size - 1] = 0, then memset(head, 0, 2 * (hash_size - 1)) ===== *)

Lemma bd_bg : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> flush = 3 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf64)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memset) : word) M s6u_rom)
    /\ DI m1 M (set_head X (arr_set (ds_head X) (hs - 1) 0))
    /\ HREGS R /\ getr R 10 = zw HD /\ getr R 11 = zw 0 /\ getr R 12 = zw (2 * (hs - 1)) /\ getr R 2 = zw SP
    /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word)
    /\ getr R 19 = zw (S + 5932)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 19]%bv = false -> getr R r = getr regs r).
(* zlib 1.4 (                 ; STATEMENT CHANGE on a code fact, as Defl6u_4b.bd_b's): before the memset the 1.4 code
   forms s3 = &s->insert (`lui a3,1 ; addw s3,a3,1836 ; add s3,s0,s3`, flush_pending+0x78 in the 1.4 UBSan ELF) for the stores
   after it (slid, insert), so x19 is written and its value is stated. *)
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_3 ()) [] "#0;Xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1Dg007iS1Ef2f1f0O<g009:S1F!s],5flush!s[$f4O5g00:FS1Gg00:`S1H!sG'g00;>S1IQ11!u[+JO3f2Q!t^HQ1DQ1Ef5f4f3!tT$;\S1Kg00<7S1Lg00=9S1MQ1I!vl11!w%71!s/1!t^,NO1S1OO1!s$/S1PO1S1Q!s<3R!t:71Q!sO5S!tc:1Q1P!sR1O1S1Tg00>F!u{=O6S1U!vH1g00?PS1Vg00?mS1W!sV$O1!tE$!y]$XO2S1Yf5f4O;Q!vS$AMS1Z!w<M6f5g00BWS1[f4O1g00D2S1\!s2&EKS1]!s2&FdS1^f4O1O?Q1KQ1GQ1Hg00H=S1_f4O1Q1_!tm&O3!sG/IXS1`!sG%`!sG-GQ1HQ1W!s?%!uO'O3O2O2O2g00K6S1aQ1>!s%$aQ!{P$!uX%KPS1bQ1Mg00LTS1cp,2fxf:g00MVS1dQ1<!w]11!w]-!s8/1!s21!y?&eO1S1fO1S1g!x%,h!x<3O1S1ig00N9S1jO3S1kf8g00NUS1lO5Q!tc'1Q!t^62!yI7!ty2!zm$m!tD5!tP1nQ!tK%of0Q1lO5S1p!wB&!}-N9f0g00OaS1qf7g00Q;S1r!wc$]f7!xh$RNS1s!x+,!uD$3O1O2S1tg00RkS1uO4O2O<!tJ$!#3G91O5S1v!y0'=g00SIS1w!vB&5!vB'4O1S1xO1!uQ&y!x{$TKS1zg00UPS1{p,1p!uv%|O3S1}!sy+Q!st21!st&~!st'20O2Q1zQ1uO1O3S21!sa<mO1S22!s\&3!s\&V!tr'!yA%24Q1tO2S25O1S26O3S27!sw824!so&8!so&!wF'IQ1;O1S29O2S2:O1S2;O3S2<!te<3!u@+=O2!yr:!{@/!zv72>!si&?O3S2@!v\?1!#3l$2AO1!tG+B!u:$g00VWS2Cp,!#5[/!|y8~!tE%D!tX5EO2O1S2FO3S2GQ16Q1!vi$HQ1Gg00W4S2Ig00WTS2J!zc$X\S2KQ2HQ2=Q!s/%1y!s/&20!s/'3!sA'!u@+O!u3&!s?42Q!~M$2L!sG12Bg00Y<S2MQ2HO1O3!s$/S2N!zQ$Y\S2OO3S2P!v],3f1O2S2QQ1wf<f1O2O3!#=?$i201rpB1120!#57$!s$/i211MpB0121O2i221R!s3$2O2f0Q1LQ1MQ1RQ1SQ1TQ!#8o2Q1Yf7f6O;!x5$!#8FM9f8Q1[f7O1Q1\!s,%!~M$Q1^f7!#82/Q1_!s?%!#8,5Q1`!sB%!#8$67!#8$6!tvS:f9Q1[f8!tv%!s,$]!s,%^f8!tv48!tv>8!tv;8!tv5Q!#9q6Q1b!wR$!#8&%>Q1kf<Q!#8>$!#6vU=f0Q1qf;Q!#6l';O1Q1tQ!#6K/!#6/$}Q1KQ!#4]$!#3j$!#3&$!}t%2G!zs$!zF'!z=%@!z=/!z8;!z3'!z-/!wbN<f;Q1[f:!wb%!s,$]!s,%^f:!wb4;!wb>;!wb;;!wb7!s{-<!s{><!s{;<!s{3!x]GBQ1kf@!x]]A!x]%?!x],?!x]nD!#4$$R!x`W!vj'>!vj>?!vj;?!vj5!s]-@!s];@!s]1!wGGFQ1kfD!wG]E!wG%C!wG,C!wGnH!|~[!vI'B!vI;C!vI1g00Z<!#8bCEfDf=!uI$g00[BS2S!sY/fE!sR'fDO8!sK%\NS2TQ1M!sB%fDO4!s>%]YS2UfDO1!s5%_1S2V!sM'p!sM,`;S2W!tY+fE!wf$g00aCS2X!sz%g00bHS2Y!x%%2XfEg00cQS2Z!#CX$Q1!sA$=g00d_S2[!uy$A!sw&0O1g00e8S2\Q1@O1S2]O3O1S2^Q!sP'fGf1O1Q!s?%!#<f&31x!wT$3!wP1!tP$!v21!#F5'fE!v2$Q!v,%!s=$fE!u^$Q2UfE!v$$Q!u{%F!sV&!sC%!uv-F!u[+!sf$Q!ul-FQ!ug3Q!u;/H!u;4!u65!|=GKQ1kfI!|=]J!|=%H!|=,H!|=nM!|=Z!wz2H!wz+G!wz/I!wz$H!wz+H!wz/I!sV$H!wz5I!wi+I!wz3I!wzAK!wzH!tl'J!tl$I!tl+I!tl/J!tl$I!tl5J!t[+J!tl3J!tlAL!tlD!yfGOQ1kfM!yf]N!yf%L!yf,L!yfnQ!yf[!wX$L!wX$K!wX+L!wX/M!wX$L!wX5M!wG+M!wX3M!wXAO!wXF!tW$M!tW/N!tW$M!tW5N!tF+N!tW3N!tWAP!tWB!y/GSQ1kfQ!y/]R!y/%P!y/,P!y/nU!y/[UfO!wC/Q!wC$P!wC5Q!w2+Q!wC3Q!wCAS!wCD!tK'R!tK$Q!tK5R!t:+R!tK3R!tKAT!tK@!xfGWQ1kfU!xf]V!xf%T!xf,T!xfnY!xf[!w7$T!w7$S!w75U!v~+U!w73U!w7AW!w7B!t61V!s}+V!t63V!t6AX!t6>!xEG[Q1kfY!xE]Z!xE%X!xE,X!xEn]!xE[!vz-X!vi+Y!vz3Y!vzA[!vz@!sh$Z!sy3Z!syA\!sy<!wsG_Q1kf]!ws]^!ws%\!ws,\!wsna!ws[Xf\!ve3]!veA_!ve>!sf$^!sfA`!sf:!wKGcQ1kfa!wK]b!wK%`!wK,`!wKne!wK]`!vRAc!vR:fV!#\4OcfbQ1[faO1Q1\!s,%]!s,%^fa!#\4%g00eZS2_Q1Mfcg00f^S2`!ti'!#j6$g00ggS2ag00hFS2b!s8$heS2c!vs$[fbO1O2g00j8S2d!s:/O!vg%!t'+kKS2e!t'&24Q2a!s%$b!#i%$fQ!sw&\!sc%Q!sr&\!sr6Q!#nj&!sm$!s`+]!s`1]!s`-g00lRS2g!tY'm^S2h!sj%!v[&1SQ1^!sX$6!sV%neS2i!sV$!sH$!sD'!#TE%ooS2j!sA23!sA$11DS2k!wmMdfc!sg'<g012RS2l!sK$!vf&!uy&!uF&!sQ'5!y|/!|[GhQ1kff!|[]g!|[%e!|[,e!|[nj!|[[!y#$eQ!zs3!yp'!y1'[fd!y1/!s5&!yk/fQ!zZ0!zM-e!zM1e!s`5!zM;!s`0]!s`0g!tB&!zC7e!zC&Q!z>%f!y{+e!z>&Q2j!s<2!#7t$!z4Ngff!sb'<Q!z/-!xC$!u[$!xQ+!sL%!z/2!us'g!vU<f!vU1f!vU3g!vU<!s`0]!s`0g!tB&!vU7f!vU1g!v?+f!vU-!s<1!vUThfg!sb'!vU0f!vU%!s,$!u$$!sL'!vU-!}\GlQ1kfj!}\]k!}\%i!}\,i!}\nn!}\`i!yA<h!yA1h!yA3j!yA<i!yA1i!yA3j!yA9i!yA1j!y'+i!yA-!s<1!yAT!x6$!sb%!yA0!wW$\!s,%!we&!sL%5!|n7k!uq<j!uq1j!uq3k!uq9j!uq1k!u[+j!uq-!s<1!uqTlfk!sb'!uq0j!uq%!s,$!u$$!sL'5!|2OpQ1kfn!|2]o!|2%m!|2,m!|2nr!|2`m!x]<l!x]1l!x]3n!x]9m!x]1n!xG+m!x]-!s<1!x]Tofn!sb'!x]0!vu$\!s,%!w'&!sL%5!{N0!u5$o!u59n!u51o!tw+n!u5-!s<1!u5Tpfo!sb'!u50n!u5%!s,$]!s,%!sL%5!zjMtQ1kfr!zj]s!zj%q!zj,q!zjnv!zj[!wy$q!wy9p!wy1r!wc+q!wy-!s<1!wyTsfr!sb'!wy0!v;$\!s,%!vI&!sL%5!z--!te$s!tO+r!te-!s<1!teTtfs!sb'!te0r!te%!s,$]!s,%!sL%5!y^KxQ1kfv!y^]w!y^%u!y^,u!y^nz!y^[!wQ$u!w;+t!wQ-v!s<+u!wQWwfv!sb'!wQ0!um$\!s,%!u{&!sL%5!y6+jfw!tJ+v!tJWxfw!sb'!tJ0v!tJ%!s,$]!s,%!sL%5!xsI|Q1kfz!xs]{!xs%y!xs,y!xsn~!xs[jfy!w6+x!w6W{fzQ1^fy!w63!uT$\!s,%!ub&!sL%5!xX&!t2N|f{Q1^fz!t23z!t2%!s,$]!s,%!sL%5!x@Fp+01AQ1kf~!xC\p+01@!xF%}!xF,}!xFmp+01C!xI[!w#N~f}Q1^f|!w#$1Kg013]S2mf~O1Q1K!sn%!s3&Q2Wg014mS2n!sz@Q1^f}O1O8!vC%~!yp&Xf~!$I`+DO2S2oQ1DO!#_m2!wc$!#mr@!xv-!th$\!s,%]!s,%^f~!xvNEQ1k!w2$!xy`D!xy$p+01B!x|+!s4$!y#qG!y#W!sT%f0Q2m!vz$!xG-!tq+KQ2WQ!xEE!sf&!xH%C!sd%!xK&!ur%!xA=D!#s5B!t`,C!t`RB!t`'D!sd%!t`-C!t`>E!#oc>!yy,!t`+\!s0+]!s0+^!s0&!z,LI!z,&G!z,`H!z,+F!z,0F!z,qK!z,_!x>,E!x>RE!x>'G!uJ%!x>-F!x>>H!#t{B!tNKF!tN'H!tS$!tN/G!tN>I!#qi<!yd1G!yd+G!yd+G!yd+G!ydNM!yd&K!yd`L!yd+J!yd0J!ydqO!#4k`!x+KH!x+'J!w[$!x+/J!x+>L!#voA!w,%!sf=M!#vo:!xj1K!xj+K!xj+K!xj+K!xjNQ!xj&O!xj`P!xj+N!xj0N!xjqS!xja!wD$M!wD>P!wDIN!wD+N!wD+N!wD+NO1O5f0!sZ2O!sZ+O!sZ+O!sZ+O!wx%!$OI&!#o]&!tb$O1O2Q1VQ24!$PU,2S2!wp'!sX/\!sX-!$Q%6!#\~&!sM-`!sM2g0168S2qg017GS2r!tp&PO!v9$!s5$!sW&1S2s!t'0Cg018aS2tg019AS2uQ1Hg019aS2v!sm/!$b}$wg01;=S2x!sA/S2yO2Q2CQ2tQ!sf$Q!sa%!tA'O2S2zO1S2{Q!s_%!s?/|!t\$g01<[S2}Q1uQ!st%}Q2{Q2w!y;/!|+JV!|+&T!|+`U!|++S!|+0S!|+qX!#I^Y!z25R!#c4$!yx<S!yxIS!yx9Q2qQ!yn+S!yn%!y_2!xm3!sO'!yP%~Q!yK+!s<$S30O2Q!xm&Q!xh%!s9%!xh%~!xh1!uH7T!uHIT!uHFT!uHKT!uH+31!uH,!s<$S32!uH52!uH+31O!{0SZ!{0&X!{0`Y!{0+W!{00W!{0q\!{0g!xF$V!xFIW!xFFW!xFKW!xF,3!xF,!s<$S34!xF54!xF,3!zf>!tw$X!twFX!twKX!tw,5!tw,!s<$S36!tw56!tw,5!z=R^!z=&\!z=`]!z=+[!z=0[!z=q`!z=g!tg$Z!wuF[!wuK[!wu,7!wu,!s<$S38!wu58!wu,7!yl2!tN/\!tNK\!tN,9!tN,!s<$S3:!tN5:!tN,9!yCPb!yC&`!yC`a!yC+_!yC0_!yCqd!yC]!wL/^!wLK_!wL,;!wL,!s<$S3<!wL5<!wL,;!xr0!t/;`!t/,=!t/,!s<$S3>!t/5>!t/,=!xSNf!xS&d!xS`e!xS+c!xS0c!xSqh!~pa!w,7b!w,'!w&,!s9&!w#2!sE+c!sE'!#@d$!sx4!sF&!s&$2!sf6d!sfBd!sf,!x2Jj!x2&h!x2`i!x2+g!x20g!x2ql!#i}Z!vd1f!vdBg!vd,g01=7S3?Q1!#H,0!$5G$1H!$+d$!vg%!$@Q:f0!$@D'!vJ$!t&$7i241z!tr$4frQ2pfEO6!st,i!$AG=p!su0!$6j&!tr0\!t7+!tr0k!$7g1!th,!sW$!$40%!tc&o!#BR+fB!tj/j!$8U2!sN+!st0i!tg7]!t6+!tg0l!$0D1!tg,!sW$k!tg0l!#<|+f?!tg/!$6i3!%<G+!st/!u]&g01=S!{LC!%<U'ra!{Y/,2HH!{5&!}Z%D!sD$!yj$!s0$g01>gS3@Q24!%8A,fO1S3AO1S3BO1S3CO2S3DO2S3EO2S3F!sv-up,1SO2S3G!zd$!%8\2!%@n-1Q!%8O53HO2Q!t&%IO2S3J!t&%g01?DS3K!{u$!yw&!{o&C!z0,2p!sc&O2S3L!td/!xh+!s[,e!s[7M!s[0!%??'2S3N!s^&!wp+!#Xe%!#B>'!sf$O!u2&PO2S3Q!tP1Z!tP3!$T8,!tP,R!s[1h!tP,S!s^'h!|o-!vr'2L!v_'TO1S3UO2S3V!t[&WO2S3X!s~/g01?`S3Y!yH$!ta-!s8+Q2|O2S3Z!te+[!sb/@gS3\!sb+S3]Q3K!se$!s;'!|D&2sO2!uQ-^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3e!#94$3FQ3e!#8WH22!#8W$20!#8W^21!#8W'o!#8W/o!#8Wo24!#8WY!v/&KQ3JQ3d!v8J6!v8&4!v8`5!v8'23!v8/23!v8q8!v8[!v/%KQ3LQ3c!v8J:!v8&8!v8`9!v8+7!v807!v8q<!v8[!v/%KQ3MQ3b!v8J>!v8&<!v8`=!v8+;!v80;!v8q!%@`Z!v/&KQ3QQ3a!v8JB!v8&@!v8`A!v8+?!v80?!v8qD!v8[!v/%KQ3RQ3`!v8JF!v8&D!v8`E!v8+C!v80C!v8q!%=+Z!v/&KQ3XQ3_!v8JJ!v8&H!v8`I!v8+G!v80G!v8qL!v8[!v/%KQ3[Q3^!v8JN!v8&L!v8`M!v8+K!v80K!v8qP!v8[[Q3^g01Am!#H}c!#H&%!sN%O2S3fQ2}!s6'Q1IQ14!#Bj$gO2p!#4\$Z!viPO!w\&[!vv$O!#y$%!s0%]!s0+^!s0&!%O/$!#L/&2O!$i}D!t,$!#EA$d!s82!$_W,!ss&!$`<8!si4\!si=!$Ws9!si4]!si3g!tT,!$Pr5!sT'!$Pu+!sR$!sI$!sE-!$Ji%!sB8!#YU$k!wcPP!uK&!sk+<!#}y02!#~U'2!#~U'2!#~U'!sX$!$qmRp+02T!}[&R!}[`S!}[+Q!}[0Q!}[qV!#YZZ!yK'Q!{'IP!{'4P!z@6R!{'?Q!{'4Q!si8!{'>Q!{'4Q!{'6R!{'<Q!{'4R!zg/Q!{'1!sB4!{'WS!uK&!sk+!{'3Q!{'+Q!{'+Q!{'+QO!$ri:!t'$!w6?R!w64R!w66S!w6?R!w64R!w66S!w6<R!w64S!vr/R!w61!sB4!w6WT!uK&!sk+!w63R!w6+R!w6+R!w6+RO!$sJRp+02X!#39%V!#39_W!#39'U!#39/U!#39pZ!#39bU!z4?T!z44T!z46V!z4?U!z44U!z46V!z4<U!z44V!yp/U!z41!sB4!z4WW!uK&!sk+!z43U!z4+U!z4+U!z4+UO!$t=8!t%$!vI?V!vI4V!vI6W!vI<V!vI4W!v,/V!vI1!sB4!vIWX!uK&!sk+!vI3V!vI+V!vI+V!vI+VO!$tmPp+02\!}U&Z!}U`[!}U+Y!}U0Y!}Uq^!}UcY!yG?X!yG4X!yG6Z!yG<Y!yG4Z!y'/Y!yG1!sB4!yGW[!x%&!sk+!yG3Y!yG+Y!yG+Y!yG+YO!$uW6!t#$!u\<Z!u\4[!u@/Z!u\1!sB4!u\W!u6$[!sk-!u\3Z!u\+Z!u\+Z!u\+ZO!$u~Np+02`!{{&^!{{`_!{{+]!{{0]!{{qb!{{[!xZ']!xZ<\!xZ4^!x>/]!xZ1!sB4!xZW_!w>&!sk+!xZ3]!xZ+]!xZ+]!xZ+]O!$v_4!s}%!tj-^!u-1!sB4!u-W`!sp$!sk-!u-3^!u-+^!u-+^!u-+^O!$w$Lp+02d!z`&b!z``c!z`+a!z`0a!z`qf!z`[!x+'a!wh/`!x+1b!sB/a!x+Zc!vj&!sk+!x+3a!x++a!x++a!x++aO!$w[/!sx%!te-b!teZd!sp$!sk-!te3b!te+b!te+b!te+!%H'%!yiJh!yi&f!yi`g!yi+e!yi0e!yiq!%H3[!wc$e!wc/d!wcZg!vK&^!uU&!wc4e!wc+e!wc+e!wc+!%E_%!tGVh!tL$!sm&f!tG6f!tG+f!tG+f!tG+f!$_7L2l!y&&j!y&`k!y&+i!y&0i!y&q!%CY[!wEQj!u?&!vk$h!$xr%!$sO$2jO1!$qm-!s6&!$f#K2i!$f#%2!w<%!zV&X!wI%!$`y;2l!$xjJ!tb+\!s0+]!s0+^!s0&!y4K30!y4&n!y4`o!y4+m!y40m!y4p32!y4W!sT%!$xv&2l!xM2m!xMRl!xM'n!sd%!xM-m!xM>o!$xvK2n!t`Rm!t`'o!sd%!t`-n!t`=30!$xvK!t`%\!s0+]!s0+^!s0&!z,L4!z,%32!z,_33!z,'31!z,/31!z,q6!z,_!x>+30!x>Q30!x>&32!uJ%!x>,31!x>>3!$xvi31!tN'3!tS$!tN/2!tN>4!$xvI32!yd'!s0%]!s0+^!s0&!ydL8!yd&6!yd`7!yd+5!yd05!ydq:!#4k`!x+K3!x+'5!w[$!x+/5!x+>7!$xvD36!sf>8!$tXG36!xj+6!xj+6!xj+6!xjN<!xj&:!xj`;!xj+9!xj09!xjq>!xja!wD$8!wD>;!wDI9!wD+9!wD+9!wD+9O1O5g01C>S3h!vdC!$$j=!%pX&!s%%fO1S3iO1S3jO1S3kO1S3lg01DNS3mg01E9S3nQ3l!sV&3lO1S3oO1S3pO2Q3KQ1I!&cm$3q!s1$8O1S3rO2S3sg01EQS3tg01F6S3uQ1HQ3nQ2tQ3Kg01FUS3vQ3lQ3qg01G7S3w!sH$qO2Q3pQ3rQ!s7&!st$xO<Q2Mg01GQS3yO1g01H=S3zQ!s3']S3{Q1H!s3$I;S3|!s3+YS3}g01J=S3~!s;'JhS40g01KGS41Q41g01KgS42g01LGS43!$z$$M2S44!tc'S45g01MUS46Q!s<&rO2S47O4g01N<S48O7g01N\Q!t6&Q42O2S49g01O>f0f2Q3wQ2Ig01P0S4:O2S4;Q1G!s9&Pf0f2O2Q4:O3dg01Q<!{V$uf1O3O4S4<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3sf0i287__arith!s<$8O4O>Q2X!yP%g01Q[S4=!t7$Hg01R8S4>g01RTS4?!s<%O2S4@Q!y&$S4Q1D!z+%2sp!z11O6S4Ag01TAS4B!s`%Q1u!}X$S4CO4S4DO3g01TaS4E!sF&4DO3!|>%1KQ2}!#^b'g01U>S4FQ1<f0O2S4G!z%%4GQ3VO!vr$Hf4f1!&uH%2S4IO2i292Hx!}S$9!s+$!t#$4H!}?0>!}?1!sQ$!}?$!|`a3oQ3mQ3n!s/$!{~-eO1S4J!y>&KQ3tQ!{l1Q3vQ3oQ4J!{Q&4J!{b,!{W%!{E$Q!{M&Q!{H&Q!{C&Q3}!z%,0Q!{/$Q42Q!z}$!zb&!sy$46Q47O4Q48O7Q49Q4<!yZ%!yN%!yE&4Kf0!y:6Q!y5'Q4>Q4@!t~$AQ!xA%LO3Q!x<,L!x<1!$QN+!x-/Z!x-%Mf6f1Q4I!#6M%!wx/M!wx0@!wx:g01Uh!wn3HPO4!wB$!$Wx%g01W5!sK=!$TX,g01XE!sP9]g01YS!sB81K!so%g01ZaS4N!ug&!ud&!s5'Q!$Z8$29O2S4OO2!t<$[k!sxC]9S4P!sx1!s5'Q!sm+^B!zvSp,2HFO:g01_R!$Xm&!#<e&!$[949!$WH%4!&{{%S4RO2S4SQ4RO2!sW4!s%5;!$[o/4T!s1,UO1S4V!$Wl$!snE!s%$3TO1!s$;Q4S!v1&_lQ1D!v-/!#4Z3p,2HLO8!y{$Hg01a=S4Wp,1S!}`&XQ1uO3g01a]!sqPQ4!#{1+!sq&Y!sq'c1!sqK!zY&Z!zY-dC!scQ!$[k,p+03F!&ws:p+03KO!%8W'=!#AE%L!&pj%3r!&s3$4ZO2Q1z!|b$!$z2+!sU-28O2Q2;!sA7!&q\'2AO1S4[!sx&\!sx$!}7,1S4]O3!sb;12!se&^O1S4_!sj&`!td&!$B>%!&lbLp+03O!#Ev%M!#Ev_N!#Ev'L!#Ev/L!#Evp!&RuZ!vm/NQ!x5BO!x5=OQ!ww$!wi4OQ!wK<!sg1P!t&=P!t&:P!t&9!xMJS!xM&Q!xM`R!xM+P!xM0P!xMqU!xMfR!w$=S!w$:S!w$;!se1T!se:T!se7!weJW!we&U!we`V!we+T!we0T!weqY!wefV!vc:W!vc7g01eS!ug&3HWFO!$}4'!'+j&!$o#+S4a!s@$!$t''4VO2S4bO2g01fc!t2$!vg++03Vp+03>O5g01h4S4c!#xM$3W!$rU,4QO1S4dO2S4eQ3jQ1`!s_$O1O5!$v^%!s8%WO1Q1HQ!sj+YQ!sV$f0O5!u|$4f0!tf,p+03DO6!sT,XQ!t++!uB&5g01i7!sp$!u$/Xp+03@O5!t7/!$tR3!'7K%S4fO2S4gQ3p!$rg+!u+&!$T#+H!wI0]!wI'f0O1O3i2:!#;h%B012:f4Q1J!uv%6!s]0\!s]'Q1JO1S4hO!#Jdcj!#Jd&j!#Jd+X!#?/%i!#J\9j!sI$w!uK$XO2S4j!#J_q1X!#J_Ki!#J_Hj!#J_+k!#J_/k!#J_0!$8V'!#J^-OO2O2S4lfT!#J^:l!#J^/^!#J^<j!#B4K2}Q24!$yP,g01kT!#DIS!$:v,O2S4m!#DI&lfS4ng01mGS4og01nPS4p!{Q&_g01oWS4qp+03ag020\Q1HQ2K!{7$1S!s0%Q2:!s9'!{J&!s=&!#Ec&!s5%!tO,!s5%!%$?+M!xr$!'56/4rg0219S4sO3S4tg022AS4ug023ES4vO4S4wO3S4xg024JS4yQ2Og025SS4zg026ES4{!|%&|Q4|O4S4}Q2KQ4og027NS4~g028WS50!#]#0!s%^3pO1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IQ4dQ3jQ!uG5!sF%JO1S5KO1S5LO1S5MO1S5NO1S5OO4S5P!v:%Q4~Q5IQ4fQ3pQ50Q!sM%QO4S5R!sH'!w0&9`g02:RS5SQ5Qg02;[g02<dS5TQ29Q5Sg02=mQ5OQ1IQ1!u^$UO2Q4{g02?6!#N-G!s%/4U!#N:<O!w9$VO1S5WO1S5!$Br$2Q1IQ3!v\$YO2S5ZO2S5[Q!uC%\!uC2?TS5]g02@Fg02AOS5^Q4{Q1uO1Q5QO2Q5^Q5[!s9$!'EK%1O2S5_O2S5`!sP'O4S5a!s~/Q5]Q5Q!sE/b!sE04zQ5T!#<C'5[O2S5c!sU/dQ2MQ4oO1O3S5eO3S5fO3S5gO3S5hO3S5iO3S5j!#6~&JO2!~L%g02BXS5kQ4wQ4|O2S5lQ5lO3eQ!~7,!sB$}O4eQ4n!ta$xQ5PQ5ig02C]S5m!sN,!#;m0!%3V,6g02DhS5n!~+1!#:~%!s9-f0O3!#=%$g02EFS5o!%9<13^!vq'!|Q$q!%-H&tQ5!%+]$5rQ5oQ2zO1S5s!sD'{O2S5tg02EkS5u!#5615vQ!%0N$1u!s7&w!s4&4m!#j[&!s+%S5xQ5up!#T-'5yQ!%3P$1u!s7&z!s`'X!s`3{g02F\S5|Q24Q3CO2S5}!#SH&!tC$~!so'C!#<?%uQ3D!sl260Q5wg02GDS61g02G`S62!sw%f1!vX$000i2;2Ha!vd$;S63Q5wQ61!t''!sx/!sF$4Q5u!#Ub165Q3SQ!uB,Y!tT36Q!u=%29O2S67Q!u2+29!u2+4O!s\38!tX&!u$%29!u$,!tz'9!tz04OO2S6:!t}1;!x{$!#>k0g02HDS6<Q1Hf1O2S6=!#>uGg02HbS6>!z?$3O2S6?g02IES6@Q6?!#?&Ai2<4__x1!u1$<S6A!{3+f0!{'%1!s>$B!#E1-O1!#?\$i2=8__sat133!s8$=i2>!s8'4!s8$>i2?!s8'!tG%?i2@!s8'!tS%@i2A!s8'7!s8$Ai2B!s8'8!s8$Bi2C!s8'9!s8$Ci2D5cstr!#A9$Di2E4cstr!s4$EQ4W!}W-!%<X%VQ3rQ2tQ3jO1S6CO2S6DO2S6EO2g02IlS6F!s[-6EQ3m!#AP&u!#Iy/6G!y4$!sQ-O2S6H!#JU$!sC3!tK/1XO2S6IO2S6JO2S6K!tH$JOS6LQ6GQ6H!s+$Kg02K8S6M!s4$GQ3wp-0Q6GO2O3Q3t!#CD%3K!wl$!#Bg%!s4$!x|%K^S6NQ3K!#kr$O1i2F1y!sM$F!sS%S6O!#556!#6T&!u_,Q6EQ6Jg02L<S6P!tF&!s%/3@!tR/!s19!sJ$!sS$w!tn%LbS6Q!t|+MES6RQ3@!t|&4O2i2G1m!sc$Gi2H1n!s1$HS6S!|~$4!tu&24O2S6TQ6DQ6IQ!tl81V!tlE!sJ$!tl+Q!tg'Q6RQ1V!tb,!t]%!tX'UQ3r!#Ii$Q6CQ1Xg02MiS6V!#JN%!s%%2tQ2t!v2;u!u<'tf0O!#Q|&3S6W!#K#%4jO<OBOBO<O6Q5qQ5rQ5sQ5tQ5vQ5xQ5yQ5{Q5}Q60Q63Q64!#4x%6IO2!#4u+!s4$!#4u$6J!#4u0!#4r/6I!#4r2!#4o/!sb012;Q65Q66Q67Q68Q69Q!#4{7Q!#4l+g02NNS6X!#4q6g02O2S6Y!#557!#MCF!'^Q'6Zg02OVS6[!#5L+S6\!skA6?Q6[!#qo&VO2!s^+]O7S6^Q2\Q41O1Q!to^uO2S6_Q!te1`!teD46g02P=S6a!sr,!{Y%bQ10Q1:O1O3S6c!sy&O7O8!#82:!xA$!#zz$!#W{-f0O2S6dQ2}f0!#Wk$6eO2S6f!#5J'!#9|$gQ3Kf!#4u&5UO2S6hO2!y%0<!#8l-fDO2!#8n$!#8b$!#8V$!#8J$!#8>$!#82$!#7~$!#7r&I!#8+%4!#7u$Ii2J!s8'!#9d$J!#85$!#8,$O4O3O6O8Q1aQ3z!'Eo$6iQ6i!#_2&?Q6iO1S6jg02P`S6k!#Cd%`Q1zQ2CQ5kQ!#OI$bQ4tQ4uQ4vO4S6lQ5IO2S6mQ4dO2O1Q3jO4g02QaS6nQ6i!vR%o!#\B%Hg02RCS6pf0O1Q5kQ6lQ5OO2O3O2i2K2bs!wA$KO2!#E^25P!#E^0RQ5hQ!#EY-!#YG/!s/+f5Q!#ER%!s@+!#EQ'!sI'!#EP'!#3=G!~%56AQ!#>+$!#T'&1!x;S!wo/!#T5/!#<u2pO1S6qO2S6rO2S6sO2Q6F!sU,6s!#<o%3NQ3K!s>/O2S6t!#<\$!sB2!t1/!#D3$!}6$vO2S6wO2Q6LQ3NQ6t!s+$wQ6M!sg$N!#<Q%3N!#<QA6O!w[5!#;}&!#WS'Q6sQ6vQ!#;w^!#;2'6TQ6rQ6u!#;#_!#:N/qQ3rQ!#:IM6W!#]v,!#:1O!yr5!#:C%u!#:C/u!#:C+v!#:C>u!#:C@v!#:C0p-0!s%%!vO02KQ3yg02S@S6xg02SlS6y!~#%TUS6z!s1%U>Q!#6l'{g02UgS6|!x+$kO2S6}O3S6~Q!s_$Q!s?%2fO2!s1'bO2S70O3S71O3g02VPS72O2!#;g&O3!#If,W<S73Q1HQ!s+%!#ad%f4Q!#I|$2O2S74O4f1Q!sM/!s+%!sI%3O2S75f4!sb'O4f4!sG04O2S76!sG/!sI$!s4+S77O4S78!#K2'!#=?8!#;IW6ZQ6[Q!#Ka%NO2S79!#:N%g02WZS7:!sc7f6O6S7;O7S7<!#<p+!tdn_!td-1Q1xO1!#>8'Q!ta:7O6S7=O7S7>!taZ!#>2Ag02X>S7?!to$?g02XaS7@!s4$bQ79O3O3!u+$a!s9&10Q3BO1O3S7A!#?=&7BO7!vO~!vO+8O1S7C!#Ad+7D!vU;8O6S7EO7S7F!#B&B!#AJG!uv-<O3S7G!#A5,!s$%!#A;@i2L4__x!#H=$Li2M4__x!#;v$Mi2N4__x4!s4$Ni2O4__p!#Rw$Oi2P4__p!s^%Pi2Q4__p!s^%Q!#3p8!#BI01O2S7!}B&I!#B>+!s6$Jf6O2S7!%an+f2!$0s$2Cf!&=n%f!#}z$3DO2S7L!#tL+uf5O2S7Mf9!s:%7JQ3Kf4!$3t%!#6I-!s+212<!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Qf0Q3IQ3WQ4b!$uf,1S!#PL-!#?^&Dp+01Tp+01\!%n7$;!#>vWI!s+$!#Cs;!#Ck-6jQ!#C^36mQ4f!#C@$pO4Q!#C1+Q!#C+0Q!#C+$!x0$!#B~6R!#B~0\Q5g!#NEM5UO2S7N!#;'+5U!#;'+h!#\?17O!#;-/5U!#\?37P!#;10h!#^;17Qg02YDQ4WQ2CQ1V!#W@-hO2Q5XO2S7R!#\x$7S!#IA&YO2S7TO2S7U!t$&7SO2S7V!s4'!sB$W!s4%g02Z5Q7S!s<&!#aN27Y!#>,;!t6%Z!v'-Y!v'+7T!sn3[!v'1Y!v'5\!sH&7W!u{1]Q5uQ!u\+^!u;'RO2Q6:Q7V!t61_!}m+!}p4!#>h/ZRS7`!#=q%3lO2S7aQ6x!#>;%70Q6}O3Q72O2S7b!#={6Q!#=v62!#=e06f6!#=U,6!#=U/!~?$c!sG/O!#>O-!sx'6!s623!sF4!su%6O2!sh%O4S7d!#>2CX!#8{Z!#:g$!#:_%!#9/$eO2S7eQ6cO3!#R-%5X!}<$!#<h%!#:WA!tCGG!sr3!#:uK3A!#:m,fO8O8S7g!#<:C!s=97f!uBf!#>#/AO1!vF5!#=IL!+5P%2S7h!#;v&!uW$i!#>kwZ!wQ$e!#B/'EO7S7j!#?~~!u['~!#CO,S7k!#?{:9O6S7lO7S7m!#CR\!t&::O6S7nO7S7o!uh~!uh$4^!uc-p!t_;;O6O7S7q!yMJ?!}s,6?Q7hO3S7r!yK-!#BEH!#B=$!#B5$!#B,&R4__x!$3n$Ri2S4__x6!s4$S!#BA$!#B9$!#B1$i2T4__p!#Bi$T!#7PB}Q1u!#;?$f2!#;7+!#8E$!#A\$7O2S7s!#8O0t!sB&6O2S7uQ7WQ7J!sH1v!#CK14O2f8!#BG%sf:!#BQ&f<!#Bo-8O2S7wf!&;:$f6Q2Cf6f7!#BmA!#ByHR!s+$S!#C,4!s+$T!#C3%P!#C6%7S!#C9:7X!#C<+1f7fHp+01Xp+01`p+01lO@!#C@^i2U!#`G&!#a=$Ui2V!s8'!#s,$Vi2W!s8'!#s,$Wi2X!s8'!yf%X!s+$!#\4&2}Q!#}s$5QO2S7x!s4'[O2!#CC5\!#CC0aQ5f!#^v%25!s+$[!#`M'[>S7yQ2I!s4&\S7zQ!&,j07!$%9'Q1un010!s#$20!y9$|!sa%Q7z!&-4-f0O2S7!yO+!$&w$!sh8O2Q1u!$5@$!#`A$nQ2IQ4:Q2I!tt+Q!to'f0!tX>~!tX8Q25O2S80!#jF,81!sl=82!t_+i2Y1b!td$Y!td&2O!td3!sn'7~!u>1Y!$:eBg02\9S83!#9TX@Q6_!#4A&6!$:{;!#dE%!ua+O3g02\]S84!|y%f!$;A%!uH81u!uH+eQ81g02]:S85Q1GQ2IQ81Q2OO3S86!~}-Q80O2S87!t+%Q87Q86!s2%g02]UQ!wK/!#^}X!#5^;2KQ3y!#El+6}!s/'z!s+${!#F=&jO2O3S88Q70O3S89!#F8%!#F3+S8:!#F624f1Q77O4S8;!#D\B!x#Ab!#oi08<!#?c}!#@u&Q7;O7S8=!t9C!#Zs^7EO7S8!sg[7DQ7lO7S8?!#=7IZ!#=70!#[h%g02^5S8!s4$7hQ6Z!$>R%8A!#=R3!#=PR!#=44!#=+A2}Q24f!{s$B!#<012O2f5O2S8CQ1KQ7Mf7O2S8D!#<++3O2S8Ef9O2S8F!sJ$uf;O2S8G!|x/2Cf5!&=p&sf6!|f,O2O2S8H!#<ZE!#XOI!#<H7!#XXB;fBp+01Rp+01Zp+01fO!#<4$!#pRYO4O6!#4T7!#7U,eQ7{Q!#4O'7{Q4:O3S8I!#Sn%!#:n,8!#@t%Q8JQ8I!#4P'^X!sN1!#lPY!#~G?!|&;!~j-!#F|B46!#3J+!#{8F8B!ux%f1!#zO4!wv+O2S8K!whp7|!wc2Xg02_8S8L!yG-!w$~!w$3!$$Y-^!vVCS8M!w4$f!}7$HQ2}f!$WL$!va1S8N!#~5/B!#~5T!vb02S8O!ve/!#Ci%`O2!s1&!$Cn&2S8P!vu%!#C~1a!#C~0bQ5e!{,~!{,?!#@iW?!#@i1!{FJ!$<\$!#@q$Q!#@l&!wo/Q!{Ca!{?-xQ!w@:b!w@1!$HU'!#HE/!sk%4WQ7}Q!&Qr+!#7_%!u5$!#G+$g02`!#|V-tf0O3Q7XQ!y6$!y30cO2!ta$!t_4dO4eg02af!ta%O2O6!s$/g02bGS8Q!sZ/!$K/%}Q5jO3O4S8ReQ8Rg02cO!s?$!t/'`Q6l!+bQ$4o!ua$!s/%!$Kp&!$L@'!$MI'!$Oo'!$PB+}!$Kn+!$Tr/8Sf0O4Q!tg+`Q6lQ8SO4S8TeQ8Tg02d^S8U!u|$!$]o&cQ4ZO2S8V!$mB=cQ28O2S8WQ2;O3S8X!sG54\O2S8YQ4]O3S8Z!sG6`O2S8[Q4hO3S8\Q6!}A$]O2S8^O2fDQ8UQ8XQ8^f@!s1$ZQ8]f<!s1$\Q61f6Q1j!#b[&!t+,!u,$!$0^+c!$0^-8_Q5IO2!uG18W!sW&8_Q50Q5JO1S8`!sL4Y!sL1LO1S8a!sL4[!sL,4|!sD&6!#?0%O2S8beQ8beg02e9Q8_!vh&KQ4?!#P?$fBS8cO2S8dQ!%/k$8cQ3rQ5IO4Q2KQ!s=/24Q8`!s=54[Q8a!s=6!t^$4Q2MQ8d!y=,S8eO3S8feQ8fQ8UQ1KQ3GQ3K!$e31!s%y5WO1!s$_S8gO1S8hO2S8i!#Y&$!$GD'2:O2S8jQ3KQ2:Q!sJ%kO2S8l!sM&3f!u]$!$^l%3qO2S8mO2S8n!sG'S!sc$!$O$&!si%oO2S8p!sH'!$2I0!sH%!so$r!sH&!$HI21IQ5VO1S8sO2S8tO2S8u!{]&vO2S8wO2S8xO2S8yO2Q8UQ3GQ8iQ!$T\4a!ux$2S8zO1S8{!uk'tQ8z!s>%|!#OsU!#>IY!#cYR3O6S8}O7S8~!#?'+`!#JgGOS9!#J='!#IY&0O2S9!#{X$92Q6g!#Ha3OS93f0Q3Ip,1Sp+01iO3!#:^_8{Q!v~~!v~J8}!#><@!#O9'!%?P%HO2!$'x$!$'e'O7S94!#fEK!%@B'!{M$95!#S~&96!x$I!w}+f1Q!$#r$0Q!&fu'O2S97!$C]$!t,%8!x45f0Q3G!x1jO4Q8UQ8lQ8y!s/$jQ8k!xE~!xEN!wM@!$J6%RO2!#XJ/Q8}!#q}P!#U-$!y2+29O2O3S99!#LvI!x?2Q2}Q4Rf0O2f1!%74%uQ1sf1!$]^$9:!#I]0!x<,E!%3I&1m!}H~!}H~!}HQ!#or%!}5,!wyI99Q46Q!}#+!||Wf0!|t&Q3KQ9!#;U$!wY8!x8$!w\$O2!wck!|z&nQ8xQ8UQ3fQ8m!wwYQ90Q!#7q$g!$|6'+01O!yS~!yS<!yPY!#NnE!$TT%J!$>@+!#7HN5!#WqM!#ON$0Q1JO3!$SY%q!#W{2!w--3h!#T>a!xv%pQ8w!xv$SQ8o!xvc!&=o,+01U!#=n~!#=n~!#=n^U!#=n5!yI+!#=3_U!#=3'Q!#<~:S!wFo!y7&rQ8v!y7$NQ8q!y7cP!#Hm'p+01]!y7~!y7?!#ptG88Q71!#pP3!#pM+!$M#C!$KcD!#nU[7EQ!$IBF!#n3,96!#m6~!#m6/7IQ7KQ1Kf8Q!$Eb&7Mf:O2!$ER$8h!$EPf!s+$!#l#&N!#l#IE!{|$!z8$!#F3$<!z=_!|-&uQ61Q8UQ6GQ8t!#4b~!#4bL6\Q8}O7S9;!#O7S!#Dt+6d!#O&$<!#O&7f0Q4b!#gC,E!#8:~!#8:~!#8:16]!#=xQ!#NB$s!#>]'!#8/T6e!|%%1!sm$!w19a!w1mO4!#`5,!#`9'!#Tl%g02gKS9=!#`;%d!#`;-9>Q5HO2S9?!#F7%?!~&$!#[/19=Q9>Q5JO2S9@!sO&@!sO>KO2S9A!sO&AQ3q!sO;LO2S9B!sO&B!sx>MO2S9!%,3%9C!sO>NO2S9D!sO&D!x3%2!#aT,!#Rf$EeQ9Eeg02hPQ9>!#aS%3uQ1!v&$FQ4B!$dY%5HQ8hO4S9GQ2KQ!s@0J!s@&H!s@4KQ3qO4S9I!s@4L!sZ&J!s@4M!s@&K!s@4NQ8sO4S9LQ2MQ9FO1S9M!#hN/9!uj$OeQ9OQ1jQ61eQ61eg02iZ!xa&e!xa-Q9!vj$PeQ9PQ8Ug02jdS9!#i2&d!sX&f!y;0RQ4Bg02kmS9SQ2Ig02m4S9T!%;J%!#cI-7C!#ao'9UO3S9VQ2OO4S9WO4S9XQ1KQ!t:-!t#$Q!sz$Q9TQ5[Q!%2p$3S9Y!s^&ZO4S9[!s^?YQ4:O4S9\O4S9]!#`x$9^!#`i$!y1%4g!$YR&p,1SQ9UO2Q4OO2!#a&5!'MD%S9_O1S9`!#a&+9_!s>%a!#4~~!#4~/!#`H,!#VmE!#F114f!$M|,!#4mO9!#V\&2Cf1!sn%!#VY9!#`z'k!#8va9`Q!vv~!vv3!#_vJ!vp29!#I{+G!vvX7!#Il%1!z?,!#_gAk!#8cd!#kq'CQ5kQ9R!${1$9b!xG&!ta%Q9b!tb,O2eg02n;S9cQ9RQ9VO2eQ2Ip-0Q4E!}&'WO3g02oAS9d!}K0=!sG-S9eO4Q!sl&eO2!$?],101eQ9XeQ8UQ9[Q9^!#yi&!$@S,7XO2S9fQ!#@G$9!#MJ%Q9fQ24!ty&S9gO2S9!%UZ$4!~N,9fO2Q9g!ynH7NQ7OQ7PQ7QQ7UQ!$]i77ZQ7[Q7\Q7]Q7^Q!$\5H!$[w,a!$=:+70O3!$\&&9i!sP&!$\Z+oO2Q!$\A$!s?$9i!#Kk+!s^$!#Ko'!$ZdC!$WoD!$U`D!$=ED!$U9D!$SuD!$S;D!$R#K!#5`$!$Qq6!#M9Y!,`k$!$Qc5!s+$!$Q[B7tQ7v!zv$4f2O!%aU1f5O2!$l1'wf;!#Mk'=!sP,uf9O2f?O!#79,7f8O!$PfL!#N=B!$PlzFfM!#NP'ep+021OA!#4yW!$m0-U!s+$V!s+$W!s+$!$P>0!$OT/}Q2CQ7}!#33-j!#3-%!#9e^!#9h5!$GZ,!$f,'!#KrY!#ws94O6!#:II!$y3+hO3!#]I1S9k!#LuJ!sv%8AQ6b!#;91S9l!|YNO!{~-Kf!$u6&0!$u6%!$2a$!#^<%!'Y7%Cf!'Z]'sf2!$32-S9mO2!x=,!{C:Of0Q3N!#U~5p+01_O!$Vw$!#<>YS9nQ7XQ!$=e/!ybXQ8MQ!$<61G!$<6c9oO6O4!#;i%1uO2S9pg030FQ9fO1S9q!&n?%!#>M1[O2S9r!sW&s!#>P+r!w1,O2S9te!#=`&Y!#>N6ZO3Q!#>I:ZO3S9u!#>I+u!#>I5[!#>I$]Q6!$94&!#>8+hQ1KQ5w!$Fd$g030gS9v!t9&e!%m#%g031gQ1s!yO$uO2O1S9wO4Q4:!%{0$!~X&!$:7/!#PJ,7}O2Q9j!#6w$!t9'Q!t40Q7}O1Q2f!s{5!$1H$!so%8!+2~&CQ80!%2k$9x!vc&!t&9dQ1zQ80!t&/S9yO2!#4T[!#d3D!#?v+~!#?v-!#d>5!$UUD!#>aD!$T7~`Q!#5&/!t-;!%,]C!#}eF!#6E+zQ9l!$Scq!w}88BQ8CQ!$S0$8E!#6;%3!#6;%4!#6;-!$S:$:!#>w,Q8HO2S9{!zK'H!~,/!#>o]!%+X[@fGp+01Wp+01_!#LK$!#f#_Q8UQ5wQ9y!#<~3!%v<O!$pj%b!#xV&!x9:Q5w!$aq&g032G!}s+80Q2f!}bb!xf4:!}7~!}7Y!$^%D!#nU-zO!$\g~!$\g0!|3+8FQ8GQ9{!{Ck!s+$!$[LR!{L6!{@%!#Xi[nQ3mg033WS9|Q2!'Lc&fO2!#Ji,!#9_%}!&#c+9|Q2tQ2}g034!'MB+!sU'!%KB%!$hg'2f!%JT$!&#qb!%C@%!|[D9}!|['O4!&#/+80!&#%-!#<0%t!&Wb$9~O2S:0O2O2f9f1g034S!s]-FQ1<f1O2S:!s'$!sj$:1Q:0O2S:!&5C%!s<+9xO2O2S:4Q6LQ:2Q:3!sB,!tD%!%L7,24O1S:5O2S:6O2Q6NQ:2O1!%OS@:1Q:!w'':1O2Q:0Q:6!%NK82C!%NKD!sJ$Q!%bL72C!%bL8Q80Q80!sW&8!u}$7Q9~Q:5!%O+Q!y1,!%O&$f0O4Q:4!#dh5!+/$%S:8O!%9j&2tQ:8!$b6$!#5qi!#@[7!$o:5!#N[2!s+$!%6G;5!%6G,5!s='c!s=/!%6=&5!#OA[!#N~Q8!%5[-!-F-%2S:9!$lT+::!$o\0!t/AhQ46!t5&::Q6b!#gB+!%Isx!~h$:!$@;&Q7=!t6\7kQ7E!sd\6`Q7l!tJ]pQ7n!sd/!v%W?!wnZ!x}/:9!xd$!wy'!#]lg!#]fRK!#Tm'9mO2S:;f1!#{&&2CQ:;Q24O2O!#]~43O2f6!#E{'!%/r%8E!%/r's!%/r+f5!sP$3K!%/j$!$rN%f!+K-'!#^$c!#=x[!#9Y$!tw$!#>&&:fJp!$rK&bp+01nO!#=p$!#>&Yi2Z3Hx!#;_$ZO!&;8/O8O4O4Q7XQ9oO6Q9pQ!#T}&9t!#Pe=9sO1Q!#Rf/e!#TT19YO4!#T|4\!#T|=\O3S:<!#T|':<!#T|5]e!$#t'g035:!sp/!#|Y$!ss$O2S:=Q9WQ2KQ:=Q9Z!s/'\Q2MQ:=!#il&S:>O4S:?eQ:?g036Dp,2fxQ1Mg037QS:@Q5>Q2K!%-,&!s/GMQ2I!$e^-S:AQ2KQ1?Q8cO1Q6nQ8cQ5O!#kO$!s<2Q!#9_$!s<&!sl%S:BQ8eQ9NQ:>p+03gQ4rQ4s!#|0$Q1i!&Lw%eQ1lg038!&5M$nO1S:CQ2K!s}$0!#Ca%!s4$4{Q2>!s4+8`!sK,3i!s=+50Q3j!s40k!s40l!s40o!s4,I!s~'a!s8'Q!tF,1u!sO,Z!s=-IQ!&`f$!sB'_!t&,57!t8/58!s409!uK,|!s='SQ5I!uZ$E!#EV$!sS+<!sa0=!s40>!s40?!s40@!s40A!s40B!s40C!s40D!s40E!s40F!s40GO1Q2M!xa%3!s$aS:DQ2Kg039hS:Eg03:o!$%1&f!&:6+!{j$EO1O3S:FQ2aQ5N!t_%9FQ!$,d'!$,S'!$,B'!$,1'!$+x'9LQ!$,%12b!$':%8gO1O1S:G!$hZ$!sJ0!#JR%!sB8f!s=83i!s=9j!s=9k!s=9l!s=9o!s=9p!s=85!u-952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=%!$590!s$c!t4$SQ9V!s/'Y!s/-MQ9S!}]%H!sR%M!#;$%9SO2O1Q:!}Z$4?!s%&8cQ1HO2S:IQ3uO2S:JQ8cO2S:KQ4BQ!s4$!s/$IQ3uQ4B!sV%!$6$$O4!%c#$5Q!uo%!sYEdO4Q3jO4Q5OO!#3X$K!#4n%9S:LQ8SQ3wQ4?g03<6S:MQ3z!$z?$2S:N!sy$!s9+Q!sU$O4S:OO2Q1GQ:Ng03=@Q1MQ!#<p$4:Q:AQ:Bg03>BQ1i!#;W%!#P5$4rO2Q:>O5Q!${J&8Q:OO3dQ4;g03?OS:PQ16f0O1Q16f1O1Q!$wV%6f2O1f1f0!%ek'4Ff3!'%z$F!-_k$O3S:Q!#D2$!sI,!$co$!s/$0O2!sc&6f3O1!sA$!&`w%S:RQ:Q!sB&4O1!t$$!sB&g03?m!'#d%3f0n20!#@w&12!s-%0i2[2b!#C1$[i2\2b!%FJ$\!#T4$S:SQ!uM4:!#E`$[!s+$\!s+$HS:Tf0Q1<Q1kQ1zQ1iO1S:U!#ZF&i!w7%!uM$!sK%!uO$Q1<Q:UO2O3dO4i2]1HpB212]f4f3!u+&L!&f#,Kg03@QS:V!$=8%h!$=8-:Wg03AWQ:LO1S:X!w3%!-dn$GQ2IQ!-ei$3B\g03CeQ8eg03DnO2Q:!%S;$2OO3S:Y!$|O%1w!wD%S:Z!%#-%!'U|5!t`%F2S:[!#DN%fQ:!tP$4!&gp4!'Xa%3!'Xa&!s@%f0!$}_%!u5$G7!u5&\O2O1g03H:S:]Q:W!s_$g03IB!sG&^O3!sn$!-c,&!wt$2O!&n4-KQ!vG+i!vG0_Q!v=0!uj+!ua+k!ua8Q!u\+gQ:_!u\:!#DU&g!u\:_Q!uR%Q:]Q:_!ss&!uC9!&khIk!t@&i!si$S:`!&kkZj!&kk'h!&kk/hO!&kkom!ym%aO!&knU!xD1k!xD0b!xD=!t;3!x;0iQ:b!x;/:`!w|5b!w|/b!s\&!w|3!tj0l!tj0cQ:Xf1!tj5!v3+n!z0BjQ:c!z0:!'\E%3j!z011!u2'c!u2/c!ss&!u21!z$Jo!t8&m!z$&d!z$[n!z$+l!z$0l!z$p4!%$;$:e!z$V!x6+n!$MM-:Xf3!x351wf6f1O2Q!t83!x00m!sw&o!y/0f!z80d!x++4!x+'f!x+/f!so%!x+4!t^47!t^$!u|%2!yqBn!tg%40!tg0g!z+94!']=%3n!z+15!t~'g!t~/g!sP%!t~0!z&I43!t6%41!z&&h!z&Z42!z&'40!z&/40!z&q5f!&yqX!x#29!x#-4!x#A41!x#&3!x#0i!yh0h!wh+8!wh'i!wh/i!so%!wh2!t3-2!t3&4!t30j!y4:!'\D%42!y419!tJ'j!tJ/j!sP%!tJ-!y2J7!t4&5!y2&k!y2[6!y2+4!y204!y2q9!y2Z!wK+4!wK&6!#4;/!xU-k!w1+<!%B3-47!w|0l!wD/l!v`%!wD0!w/3!'Zu%4!'Zu$S:m!t5+=Q1z!#^<%ng03JFS:o!sP&zQ9pO1S:pg03KIQ2!$:$%:q!t7+S:r!#tY+!u7%!t$2!u7+8!u70sQ:C!u7+s!t>%:F!u7>9!u7&7!u7&t!t5+>Q:nQ!u&%7Q:pQ!tm-!wn%ef0O1Q:r!'&#%9p!y5$!t/3!+hy%48!{W1?!t+,8!$:=%!t01!'&S%9f!#g+%!u|%!tm:1z!$=V$:u!sk/Q:SQ!#K:'oQ:n!#K2&n!#K22o!#K2+n!#K2%!#K,$!#3~&!/3]$nQ1jg03LFS:v!s7%O2dO3Q:nO3Q5nQ1=Q:!s+$!u|4!'[I%4:!u|1Af0!u:&:Q!u2&S:w!uz/Yf1Q1of0!uy+!s{-;!s{&9!s{1@!uc$!s|$9Q!v01g03Li!''^]!tD$!t}$!t+%9f!~d%Q1u!x8%!%R347}Q8!&S?+:7!$DK3!#|S349!#|S&xO1S:y!#|V,x!s>%z!$WUv!$EF5cO!$EFX!$NNMO2O6Q:yQ!uJy!$a5\;!$>Lf!%=3&6ZO3S:{!#xkG:{!%cP0!$avQ!#9c$!yG$1sf!/Bw-:|!$0E$:|f1O!$f,:!$x$/cO!$b8X!$T=N!'X;%WQ1u!%[@,9O!$qA&G!#=HR;Q:w!#=I%!'gN/4!'gN1g03N;S:}!#?5F?!#3o%=!#3o%!#?2X>!#?2'<!tg0<!#?2pA!#?2TfBQ:}!uv>!+yK%4<!#6g0CQ!/K,'!v/X!+y\'4!+y\/4!+y\6!/J`9C!'Qh0fCQ1yO2S:~Q1!,@W%!sA-20O2S;0Q!/Ie'!sF33O2S;1Q26!sA5!'Gw6fCQ2=O2S;2Q2?!sA5BO2S;3Q2FO3!wp01wfE!#I;,!+{KM!#:t%;!#;r';!$Pg$!wv3=!wv&;!wv1BQ1oQ;4!ww]<!sd$!wx$:!wx0:!wx1S;5!w{?BO5S;6!vM0B!w~%;7!w~$S;8!sD2!x%%9!x%,S;:!sI33O2!x%$S;;!sA38O2S;<!%cg$;=!sD3!x2$>!x2$S;?!sD3!x5$@!x5$S;A!}&1R!x2&?!x25S;!s_$CO2S;DO2S;EO2S;FO2S;GO2S;HO2S;IO2f1Q8UQ;5Q;If0!s1$6Q;Hg03NU!v\8!|G%BQ2Np+048f:Q4;O:!s_$8Q;Gg03OeS;JQ1=Q;7!#GP/=!#GP-;Kg03PCS;LQ:D!wC$O2O1Q1|f>Q1y!$D,%=Q1|O2S;MO6Q;!#@k$=Q1|!s+$GQ1!}v$|!#C/&Q;MQ:~f0O6i2^1!#8d$^!tf$:Q;FQ!ta&!#OO&;KQ!tI%!{T&1!xI'f>Q20!tN,!x^&2S;NO6Q;:!tS'!s>%!tX0!y1'!t]'NQ;0f0O6!tX-;Q;E!tX&!z3%!/T;$2Q1jQ:v!s2%!#FQ$2HeS;OO2S;P!u$3;O!u$,7XO1S;Qf>Q;O!u'+;QO2!'J@';PQ;Q!#GE';Q!u%/26!t|+!#Dg2=!#J3&!sJ+!'$+$=Q26O2!#DsE!'eD$2S;RO!$BH,;R!$BHE!#Dmje!#Dm~!#Dm,;1!xU2=Q;D!y?'!}V$=!#7g$!wA/;!#K#'ZQ;<f:Q28Q3w!#om$Q28Q2N!#6z%6!sy$?Q;C!{&'>!{&4=!y$,2>O1S;Sf>Q2=!y$,S!y$/>Q;S!y$,S!te0?!y$+!#N{,;SQ2?!'']&>!#N{1;S!#N{'2?!#N{0;2!v72AQ;B!u<'@!u<4B!u<&2Ff>Q2B!u4+2FO2S;TO6Q;A!u+&2F!u+0F!}+,TQ;3!tD-2HQ2Pf<f1g03QHf1Q2NQ2NQ4;f0O5O2i2_2Hr!sb$_!s+$0!%9V-!s$,i2`4HDI!yf%`i2a3Hms!s3$a!ub%!s2%i2b4__rc!s4$!&?J$ai2c4Hinv!s4$c!$Lx$n211100001012!s/$0!#Vm$]i2d3Hf!t`%d!sSEe2H!$A^$e!sRC!s+$!'zC%n20!sL-123000i2f1e!u-$fi2g4Hsok!s4$gi2h3Hfb!s3$hi2i3Hv!s3%ii2j5Hpin!v#%ji2k4Hsc!&|C$ki2l4Hsc!$>h$li2m4UHD!v^%mi2n4UHD!sP%ni2o3MHm!s3$oi2p1T!s1$pi2q3P1!}s%qi2r4C12!su%ri2s4C13!su%!tM%si2t3Wh!s3%t!ud$qi2u2P!$@+$u!up+0!vj;v2P!#@v$v!vD7!sR1w2P8!s2$w!sR?2!sR$x2UO!s2$xi2y4UPB!un%yi2z4UST!uW%zi2{3US!s3%{i2|3FR!#46$|i2}3Pz!+&I$}i2~3Pz!z3%~i303PinpB2130i315Pstr!vg$31i322PS!s2$2i333MO!s?%!#Mi$pi343MZ!s9%4!s9'53_H!vM$35i363HG!yr$36i373_H!ug$37!v;D383_H7!sS$8!sSE93_H6!sS$9!sSE:3_H5!sS$:!sSC!x^D3;3_H4!ss$;!sSE<3_H3!sS$<!sSE=3_H!ya$3=!sSE>3_H1!sS$>!uwE?3_H!s3$3?!sSE@2_H!sR$@!zcD3A3Hfl!x|$Ai3B3HIN!s`$Bi3C4HOUT!s4$C!uDED5H!zB%013D!tqEE3HPB!sS$E!sSEF3HHD!sS$F!sSEG3HPV!sS$G!sSEH2HW!sR$H!sREI2HS!sR$I!sREJ3Hsp!sS$J!sS=i3K2RF!wB$Ki3L2Ch!s2$Li3M2Cp!s2$Mi3N2Cw!s2$Ni3O3Hol!s}$Oi3P3Hao!s3$P!weEQ4Eout!sT$Q!sTER3Ein!sS$R!ubES2Lh!sR$S!sRET2L!v5%T!sREU2Lw!sR$U!{+EV2HC!sR$!xh%<i3W2MF!s2$W!t8C!sL$=!sLH!}_FX3HR!tY%X!sSC!wNC!sl$?!sLH@!xBEY2Zs!sR$Y!sxHL!v/HM!sLHN!x/C!v{%i3Z2MP!s2$Z!w/E[2M!}E%[!tRH!#65E\3Hpb!sS$\!syH@!syE]3Har!sS$]!sSE^3Hsc!sS$^!sS'1!{X<_4El!'B'$3_i3`3Eh!s3%`!xxEa3Ew!sS%a!sS=i3b3HS!#;@$bi3c3HRZ!s3$c!t/Ed2H!#8&$!#FG+0!u>;e3Hf!t4%ei3f3HRG!s3$fi3g3HDI!s3$gi3h1X!s1$!%G4$Gi3i2m!#<'$ii3j4reg!uH%jo").
Qed.

Lemma call_msg : forall regs m1 m X,
  DI m1 m X ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) -> getr regs 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xfbc)) : word) m' s6u_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0))
    /\ (forall a w v, cell s6u_segs m a w v -> (a + Z.of_nat w <= HD \/ HD + 2 * hs <= a) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_3 ()) [] "#0$\p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003ng005OS1Ap,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1Bg007iS1Cf2f1f0O<g00:FS1D!tG%SIS1Ef4g00MVS1FQ!uN$;>S1G!u<$!ua$HO1S1Ig00N9S1Jg03LFS1KQ15Q1IO2dO3S1LO2g00TKS1Mg00UPS1Np,1p!uB%OO3Q!t>$Q1Ef5Q!t4$Q1GQ11!t/&PO1S1QQ1JQ!s}&Q!s}$O2Q!su$RkS1RO1!sl/6!sl-!w6%1!w9+SO1S1TO1S1U!sy-U!sy0?PS1V!sd'!s^&Wg00RNS1Xg00IXS1Y!vj$O1!sM$3O1O2S1ZO2S1[!tZ17!tZ-3O1!tB-!s^'!tG&FQ1;!u$-!u-+1!s/'!s5+!s22!to&\O1S1]O1!s$=S1^!tM';Q1^!tH$Q1<eS1_O3g01eS!y6&3HWF!wy$;\S1`g01<[S1a!u9,!ur'O2Q1aQ!v%12!s%@:!tj:2S1bO2f5Q!z{HQ1BQ1Cf8f7f6O<Q1`g00<7S1cg00=9S1d!vf7!t[51!s/-!y,$eO1S1f!vQ1gO1S1h!t}1S1i!wp:!sO4j!tY:1Q1g!sR1O1S1kg00>F!ul=O6S1l!v91Q1Vg00?mS1m!wM/7O1S1nO2S1of8f7O;!vD%AMS1p!w$M9f8g00BWS1qf7O1g00D2S1r!s2&EKS1s!s2&FdS1tf7O1O?Q1`Q1Dg00:`S1ug00H=S1vf7O1Q1v!yP'3!sL%Q1uQ1Y!sB%Y!sB-!s?%m!s?%!uO'O3O2O2!zW$K6S1wQ1=!s%$wQ1@!s%$`g00KPS1xQ1dg00LTS1yp,2fxf=!|n:!x}8!x<+TO1S1z!wm3!wy1{Q1JO3S1|f;g00NUS1}O5Q!tF'1!tF'^!sM&~f0Q1}O5S20!uz&!{WN<f0g00OaS21f:g03RTS22!vH$sf:O1Q1RQ1ZQ1RO5O2!{~$Q1ug01F6S23!s1%h4S24Q1df>!#8?%5g01_RS25Q1ag00VWS26f3g018aS27f2!~C%!#7U&!~N$26!s7+Q1VQ1W!~o/O2S28f!wo$S29!~}$Rf4O2S2:!sb%f5Q27f4O1O2g01>gS2;!si$G!~{$S2<O2S2=O2S2>Q!ty%7f6f5f4O5!#;6$!s+/S2!#;K%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2@!z[%W4S2Ag00WTf0g03Sh!yn$Y\O3S2B!#7e+3f1O2S2CQ1Ef?!s2%DO3!tC'31r!t,$!zW&i242m'pB0124O2i251R!s3$5O2f0Q1cQ1dQ1iQ1jQ1kQ!~#5of:f9!}`$Q!}[O<f;Q1q!xo%r!s,%!x}&tf:!}G,!y>$v!s?%!}=::!}=;:!}=7!tvS=f<Q1qf;!tv%!s,$s!s,%tf;!tv4;!tv>;!tv;;!tv5Q!#3-6Q1x!wR$!}\&AQ1|f?!}N$Q!}NW@f0Q21f>Q!}D+>!}D:Q!}?$!{?&B!}:'Q!{,'!{$%!z{%!zv&2@Q!zN+!zE%Cf1O2!zB'!z=/!z7'!z2/!wfN?f>Q1qf=!wf%!s,$s!s,%tf=!wf4>!wf>>!wf;>!wf7!s{-?!s{>?!s{;?!s{3!xaGEQ1|fC!xa]D!xa%B!xa,B!xaGF!xaYG!xaO!vk'A!vk>B!vk;B!vk5!s]-C!s];C!s]1!wHGIQ1|fG!wH]H!wH%F!wH,F!wHGJ!wHYK!wHUYfE!vM;F!vM1g00Z<!#8kCHfGf=!#Fm&[BS2E!sY/fH!sR'fGO8!sK%\NS2FQ1d!sB%fGO4!s>%]YS2GfGO1!s5%_1S2H!sM'p!sM,`;S2I!tY+fH!wj$g00aCS2J!sz%g00bHS2K!x,%2JfHg00cQS2L!#>_&oO3!#PZ$d_S2M!uy$?!sw&0O1g00e8S2NQ1>O1S2OO3O1S2PQ!sP'fJf1O1Q!s?%!#<d&61x!wH$6!wH%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2GfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|AGNQ1|fL!|A]M!|A%K!|A,K!|AGO!|AYP!|AN!w~2K!w~+J!w~/L!w~$K!w~+K!w~/!wG$!sC+!w~-L!wm+L!w~3L!w~AN!w~H!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yjGRQ1|fP!yj]Q!yj%O!yj,O!yjGS!yjYT!yjO!w\$O!w\$N!w\+O!w\/P!w\$O!w\5P!wK+P!w\3P!w\AR!w\F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tW:S2Q!y6OVQ1|fT!y6]U!y6%S!y6,S!y6GW!y6YX!y6OGfR!wJ/T!wJ$S!wJ5T!w9+T!wJ3T!wJAV!x{B!tK,U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xjGZQ1|fX!xj]Y!xj%W!xj,W!xjG[!xjY\!xjO!w;$W!w;$V!w;5X!w&+X!w;3X!w;AZ!w;B!t61Y!s}+Y!t63Y!t6A[!t6>!xIG^Q1|f\!xI]]!xI%[!xI,[!xIG_!xIY`!xIO!v~-[!vm+\!v~3\!v~A^!v~@!sh$]!sy3]!syA_!sy<!wwGbQ1|f`!ww]a!ww%_!ww,_!wwGc!wwYd!wwOJf_!vi3`!viAb!vi>!sf$a!sfAc!sf:!wOGfQ1|fd!wO]e!wO%c!wO,c!wOGg!wOYh!wOQc!vVAf!vV:fV!#\XOffeQ1qfdO1Q1r!s,%s!s,%tfd!#\X%g00eZS2RQ1dffg00f^S2S!ti'!#t7$g00ggS2Tg00hFS2U!s8$heS2V!vw$qfe!#h4$0j8S2W!s:/O7!y>$!t'+kKS2X!t''WQ2T!s%$UO1O1S2YQ!sw&r!sc%Q!sr&r!sr6!#j8,WQ!s`,s!s`1s!s`-g00lRS2Z!tY'm^S2[!sj%!v[&1SQ1t!sX$6!sV%neS2\!sV$!sH$!sD'!#Td%ooS2]!sA23!sA$11DS2^!wmMgff!sg'<g012RS2_!sK$!vf&!uy&!uF&!sQ'5O!#Fh'!#50HkQ1|fi!|_]j!|_%h!|_,h!|_Gl!|_Ym!|_O!y'$hQ!zw3!yt'!y5'qfg!y5/!s5&!yo/iQ!z^0!zQ-h!zQ1h!s`5!zQ;!s`0s!s`0Z!tB&!zG7h!zG&Q!zB%i!z#+h!zB&Q2]!s<2!#7|$!z8Njfi!sb'<Q!z3-!xG$!u[$!xU+!sL%!z32!us'j!vU<i!vU1i!vU3j!vU<!s`0s!s`0Z!tB&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}`QoQ1|fm!}`]n!}`%l!}`,l!}`Gp!}`Yq!}`Tl!yE<k!yE1k!yE3m!yE<l!yE1l!yE3m!yE9l!yE1m!y/+l!yE-!s<1!yETnfm!sb'!yE0!w[$r!s,%!wi&!sL%5!|r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|6OsQ1|fq!|6]r!|6%p!|6,p!|6Gt!|6Yu!|6Tp!xa<o!xa1o!xa3q!xa9p!xa1q!xK+p!xa-!s<1!xaTrfq!sb'!xa0!u<$r!s,%!w/&!sL%5!{R0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$s!s,%!sL%5!znMwQ1|fu!zn]v!zn%t!zn,t!znGx!znYy!znO!w}$t!w}9s!w}1u!wg+t!w}-!s<1!w}Tvfu!sb'!w}0!v?$r!s,%!vM&!sL%5!z2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$s!s,%!sL%5!ybK{Q1|fy!yb]z!yb%x!yb,x!ybG|!ybY}!ybO!wU$x!w?+w!wU-y!s<+x!wUWzfy!sb'!wU0!uq$r!s,%!v#&!sL%5!y:+]fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$s!s,%!sL%5!xwHp+01@Q1|f}!xz]~!xz%|!xz,|!xzFp+01A!x}Xp+01B!y$O]f|!wC+{!wCW~f}Q1tf|!wC3!u^$r!s,%!ul&!sL%5!xe&!t2M!wO$f~Q1tf}!t53}!t5%!s,$s!s,%!sL%5!xPJDQ1|!vT$!xS\p+01C!xV$!w~$!xY+!s4$!x\JE!x\\F!x\O!w:QB!uF%1t!wG$!w@$1`g013]S2`!sG$O1Q1`!sz&!s6+Q2Ig014mS2a!t1@!t#&AO1O8!vb$!si%!z@%J!wZ&X!sW'O2S2bQ!sF%!#`a/!x3$!#nr@!yF,!tt+r!s0+s!s0+t!s0&!yRLH!yR&F!yR`G!yR+E!yR0E!yRJI!yR\J!yRK!sH%f0Q!xf%D!xf2E!xf'Q!xaID!xa'F!sd%!xa-EQ!xT=G!#tHB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#pr>!z41F!z4+F!z4+F!z4+F!z4NL!z4&J!z4`K!z4+I!z40I!z4JM!z4\N!z4S!xE,H!xERH!xE'!x8$I!xE/I!xE>K!#v9B!tNKI!tN'K!tS$!tN/J!tN>L!#r{<!yk1J!yk+J!yk+J!yk+J!ykNP!yk&N!yk`O!yk+M!yk0M!ykJQ!yk\R!#4yT!x3KK!x3'!zA$L!x3/M!x3>O!#x0A!w4%!sf=P!#x0:!xq1N!xq+N!xq+N!xq+N!xqNT!xq&R!xq`S!xq+Q!xq0Q!xqJU!xq\V!xqU!wK$P!wK>S!wKIQ!wK+Q!wK+Q!wK+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!x#%!$Q0&!#pu&!tb$O1O2!$bV&!$R<'2S2c!ww&!sX/r!sX-!$Rh6!#^6&!sM-Y!sM2g0168S2dg017GS2e!tp&SO!v9$!s5$!sW&1S2f!t'06Q27g019AS2g!$eU$9aS2h!sh/O2O1S2ig01;=S2j!sA/S2kO2!sk%Q!sf$Q!sa%!t<'O2S2lO1S2mQ!s_%!tU,nO2S2o!tZ&aQ1RQ!sr$1aQ2mQ2i!y-%O!#\MJp+01Y!|+&W!|+`X!|++V!|+0V!|+JZ!|+\[!#JFM!z25U!#dD$!yx<V!yxIV!yx9Q2dQ!yn+V!yn%!y_5!xr0!sO'!yU%pQ!yP+!s<$S2qO2Q!xo2q!xo,p!xo1!uH7W!uHIW!uHFW!uHKW!uH,r!uH,!s<$S2s!uH5s!uH,r!{7T]!{7&[!{7`\!{7+Z!{70Z!{7J^!{7\_!{7[!xM$Y!xMIZ!xMFZ!xMKZ!xM,t!xM,!s<$S2u!xM5u!xM,t!zm>!tw$[!twF[!twK[!tw,v!tw,!s<$S2w!tw5w!tw,v!zDRa!zD&_!zD``!zD+^!zD0^!zDJb!zD\c!zD[!tn$]!w|F^!w|K^!w|,x!w|,!s<$S2y!w|5y!w|,x!ys2!tN/_!tNK_!tN,z!tN,!s<$S2{!tN5{!tN,z!yJPe!yJ&c!yJ`d!yJ+b!yJ0b!yJJf!yJ\g!yJQ!wS/a!wSKb!wS,|!wS,!s<$S2}!wS5}!wS,|!#3n3!t/7c!t/,~!t/,!s<$S30!t/4!s9$!t/&~!xZNi!xZ&g!xZ`h!xZ+f!xZ0f!xZJj!xZ\k!~~U!w47e!w4'!w1,!s9&!x73!sE'!%7'$!w:+!sx4!sF&!s&$2!sf6g!sfBg!sf,!x9Jm!x9&k!x9`l!x9+j!x90j!x9Jn!x9\o!x9O!vk1i!vkBj!vk,g01=S!v0C5flushp,2ra!v=/,2HH!un&!x>%B!sD$!tG$!sN%!%31+!%7F$]!}f%!s'$2O2S3!uI$S34!sk-Rp,1SO2S35!u6$6p,1S!%=&<!s+%PO1S36!uL$!s$0S37O2S38Q33O2S39O2S3:!t:%g01?DS3;!vW$!uh$O1O2S3<!tD%!$Dq+2cO2S3=!si&>O2S3?!t}/!$:a'O2S3@!sd'X!sd0A!sd&BO2S3C!sd0!%7Q+S3D!sd$!t|'EO2S3F!t91L!sS,G!t9'!$PN,2S3H!sd&IO2S3J!sd1[!sd,K!sd'!s:&!w$4\O1S3L!vg,MO2S3N!t'&OO2S3P!t'/g01?`S3Q!yM$!t1%R!t1&!s;+Q2!tp$S!sk&TO2S3U!sh/@gS3V!sh-WQ3;!sh$!s;'!#@\%2fO2S3XO2!sp&YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#4%$34Q3a!#3LH22!#3L$20!#3L^21!#3L'o!#3L/o!#3LH23!#3LZ24!#3LM!v6&`Q3:Q3`!v?J6!v?&4!v?`5!v?'23!v?/23!v?J7!v?\8!v?O!v6%`Q3?Q3_!v?J:!v?&8!v?`9!v?+7!v?07!v?J;!v?\<!v?O!v6%`Q3CQ3^!v?J>!v?&<!v?`=!v?+;!v?0;!v?J?!v?\@!v?O!v6%`Q3FQ3]!v?JB!v?&@!v?`A!v?+?!v?0?!v?JC!v?\D!v?O!v6%`Q3JQ3\!v?JF!v?&D!v?`E!v?+C!v?0C!v?JG!v?\H!v?O!v6%`Q3PQ3[!v?JJ!v?&H!v?`I!v?+G!v?0G!v?JK!v?\L!v?O!v6%`Q3UQ3Z!v?JN!v?&L!v?`M!v?+K!v?0K!v?JO!v?\!%7aN!v6$g01C>!#In]!$ky&YO1S3bO1S3cg01DNS3dg01E9S3eQ3c!sL'!s%$3cO1S3fO1S3gO1S3hO1S3iO2Q3;Q1nQ1GQ18O1S3jO2S3kg01EQS3l!vB&3eQ27Q3;g01FUS3mQ3cQ1ng01G7S3n!w1$nO2S3oQ3iQ3jQ!s:%!sr%pO<g00Y<S3qg01GQS3rO1g01H=S3sQ!s3']S3tQ1u!s3$I;S3u!s3+YS3vg01J=S3w!s;'JhS3xg01KGS3yQ3yg01KgS3zg01LGS3{!#t,$M2S3|!tk,}g01MUS3~Q!s<%!tm$40O4g01N<S41O7g01N\Q!t6&Q3zO2S42g01O>f0f2Q3nQ2Ag01P0S43O2Q1D!s6&Pf0f2O2Q43O!wH$Q<!tE$Rf1O3O4S44i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q3kf0i2:7__arith!s<$:O4S45O>Q2J!yK%g01Q[!t7$ug01R8S46g01RT!s9%O2S47Q!y/$S4Q1B!yy%2sp!y~1O6g01TAS48!s]%!|9$RO4S49O4S4:O3g01Ta!sC&4:O3O3Q1!|Q%a!#MV'g01U>S4;Q1;f0O2S4<O2S4=Q3;Q4<Q28O2O2S4>fnf1!|t&2S4?O2i2;2Hx!|,$;!s+$6Q1<Q4>!#}--2!$%S1!sQ$1126p,6MEMSET!}t$p+02Q!$ZH,RQ1[Q1_g02EFS4@!#T412N!#T4$S4AO1S4B!#Nc&7Q4A!s>%CQ4@Q2lO1S4D!sD'mO2S4Eg02F\S4FQ1WQ3!uO$G!|T$RQ1WO2S4H!sU&32!|m&RQ33O2!~}+000S4I!#Q8&!sY$Jg02GDS4Kg02G`S4L!t&%f1O3pB0000i2<2Ha!vA$<S4MQ4JQ4K!t6'!t'/!sF$Np-0!{I$q!|o$Q!|w+2HDS4OQ1uf!uZ$PQ!|w+2NNS4Q!{b,xQ!|h$Q3zg0!uZ$R!sB7Q3v!s=9{!tM$!}4%RO2S4Sg02OVS4Tg02HbS4U!sA$3O2S4VO4Q41O7S4Wg02WZS4X!s{7f3O6S4YO7Q2NQ3yO1Q4WO8Q42Q44!|f%!|Z%!|Q%i2=4__x1!vQ$=i2>4__p!s4%>S4Z!v?&!{+&R!zO%[f!#ZV%!$3$$S4\!vu-=!s+$>S4]f0Q3E!z$+fDO3!}V%i2?7__sat1!s7%?i2@!s7&!to%@i2A5cstr0!s5$Ai2B4cstr!s4$BQ4BQ4CQ4DQ4EQ4GQ4IQ4MQ!x:'g00X\S4^Q3rg02ZRg02UgS4_!{;$UO2S4`g02S@S4ag02SlS4b!}g$`Q!sJ&YO2S4cO3g02VPS4dO!z\$!y7%O3!y9'Q!y&,Q!x}9Q!xx^!%xJ'4eQ4TQ!xh+Q4YO7S4f!xH+!ss@4SQ!y]$XaS4g!t+-!|X$hg02^5S4i!sP$VQ4eO3S4jO3S4k!t<&!yK=!yC%!y;%!y81!u0%f0O2!y0%l!}u'!$0h$Xf!%zx-4m!#>;$!yR3f0Q1b!#r`+p+02M!yS'!yH%!y=%!y4%!y+AQ!#4-$2<O2S4nQ!#3{'2<!#3{'2=O2S4o!#3~0p!#3A%!#3i$2<!#3i+!#3c&q!#3c/2=!#3c2r!v8'!#3f6W<S4s!wA$OQ1uf2O2S4tf1Q!#=t%O4S4u!ywZ!~t:4O6S4v!yH@g02X>S4w!y%'!yK$4hQ!#43%2!w~+xO3O3S4y!yv%P=S4z!sQ&10Q31O1O3S4{!y]'7S4|!zpJ!tI5!z^%x!z^$O3O3Q3~Q!t<,;O3S4}!znJi2C4__x!#E<$C!z|1uQ1`f!%t6%f0!zm%f!#lu$!#f}%4~!#`v$f!%tM'Xf2!{3,O2S50O2S51!xy3!{;%C!{A+3D!{A,!#5t+FO4!{G5i2D!#5o%5!s7$Di2E!s7&6!s7$E!{i1nQ4pQ4qQ4r!z13!yo'!yj,!#4LU4SQ4TQ4S!#4<&!sSC3~Q!wc,7!wc;!#9S'Q1RO2Q4oO2f!#8G$:i2F6!ue$!s6%Fi2G!s6%1!s6$G!#B?%!#Aw+!%y:-[O2S52O2O2f2f1Q!#@i4P!#@i%53O1!#@f+5!x=$!#3O5!y=&!~+4Q!~#&tf1!~+&3O2S54O4S55!#8sv4V!wM$x!#>M&56!sVBx!wP$!|j;!~;%!&1h%2S57!|z&S58O3!}z,59!#?6+!u'9!tV[57O3S5:!t;-!#9pGCi2H4__x3!s4$HS5;!wi,!yi$f0f1O2Q3;f1!~4%50!#P}$S5!#Hf%f1f!s5$=Q3;f2!~;-!x1%>!#QT&!~&8HS5?f0!~&-!#IM$6O!&$h+f5!~47!}j/!#RR%!#IK&2Jp+02O!{+03eg03U:Q1~!#P>%1RO2S5@O2p+02Ip+02Lp+02Kp+02JO@!#VKISQ1MQ1{O1S5A!#J2%}!&,90_!&,'%!$&6+<g03V@S5Bf1Q1LO2Q!&;m$`!#UE8U!#UE4Q1`g03VjS5Cf0!u\,52g03X0S5DQ1RO1O4S5E!sQ%Y5S5F!tm$!sV1O4!t9$!#Ll,Rf0!#Ll'!%E1+2!#M&,S5G!tZ-!%^y,i2I4me!&&A%IO2i2J5regs!s7%J!#}cJ2TQ!vi%!$OS2!v5$!vS%!&<c$I!&1,$5H!va&S5I!vd<V!vd8Q!v?$Q!v:%R!v:CS!v:/!u|;!ut'!uk%!uiJU!#]%%S!#]%_T!#]%'R!#]%/R!#]%IV!#]%[W!#]%M!v&CV!xm&!%c]1!xJ>X!xJET!xJCU!xJO!u7AW!u7&U!~i12Q!&8n'!{722Q!{%+!uZ31Ef4!#P5$!u`$Y!u`EU!u`CV!u`M!z|J!$Q6%2!$Q6_2!$Q6'2!$Q6/2!$Q6I2!$Q6[2[f1O2S5J!{#K!u|;!xe%W!xe14!xe<4!xe@6!xe$!tc3!x\3W!x\CX!x\G!uF8Z!uF&X!uF15Q1~f1!uF75!uF@7!{,-\!{,:Cf1!uD/Q!#:g'!ug,X!sI1!ug5Y!#:_73!$qV?!#:9K!$QO%2!$QO_2!$QO'2!$QO/2!$QOI2!$QO[2_!{P%K!{PK!uv3\!y&&Z!y&17Q1~f3!y&78!y&@:!{J%K!xy84!xyC[!sI1!xy5\!xy86!xyD!u6-9!u6@;!{:-`!{:<5!u?C\!sI1!u?5]!u?87!$yjA!{8H!$RC%2!$RC_2!$RC'2!$RC/2!$RCI2!$RC[2c!{8%L!{8K!xG';!xG@>!zW%L!x>88!x>C_!sI1!x>5`!x>8:!%#&B!ux1D!ux&d!z7<9!twC`!sI1!tw5a!tw8;!$yz?!z5H!$S-%2!$S-_2!$S-'2!$S-/2!$S-I2!$S-[2!$S-N!yr2A!#3;,f!x&<<!x&Cc!sI1!x&5d!x&8>!$~~A5Cf=!tICd!sI1!tI5e!tI8?!$yl=!yKH!$Sw%2!$Sw_2!$Sw'2!$Sw/2!$SwI2!$Sw[2!$SwN5Cf?!wNCgf@!wNAh!wN8B!$~<?!t%%hfA!t%Ai!t%8C!$z2:!xOI!$T5%2!$T5_2!$T5'2!$T5/2!$T5I2!$T5[2!$T5N!w-%jfC!w-Al!w-8F!w-:g03?OS5MQ16!s^$1!#@{$!#@`%6f2O1!uQ$!&Kt&4;f3!$+y$;!&^K$O3S5N!sx%!sI,2f1!sI%2f0O2!sc&6f3O1f!#~r%1000S5OQ5N!sB&4O1!t$$!sB&g03?m!vu&3f0n20010!s#$12!s-%0i2K2b!v?%Ki2L2b!#|+$Li2M1n!s1$MQ!uO45O!un$K!s+$L!s+$Mf0Q1;Q1|Q5A!#`x&{O2!uD+!sC%!uF$Q1;Q5AO2O3dO4i2N1HpB212!u:%<!&f[&{!&pe,{!&pe$5AO3g02DhS5PQ1<Q5A!sV$!{5230f0!yf$!#GS0KQ1~!&Ry%S5QO3i2O1b!uW$OfBQ1|f0O6!|%5o!|%&m!ss1JQ1~f!%C&$O3g03N;S5R!|yF3!$Qb%3!$Qb_3!$Qb'2!$Qb/2!$QbI3!$Qb[3!$QbIfKQ5R!u}>1!vu&o!vu1L!#Tc3!v6Q0!v6+n!v60n!v6J2!v6S1EfN!#?>+33!v<AfGg02d^S5S!zs6!v0&!zt&5Q!#7&WofG!uw&m!uw0m!uwJ1!uw,9Q2:Q!&mF'N!&mF<!vGKM!vG-2!vG9f0g03ZA!#8\$G!#<v/4^Q47Q!$9v+!sA'1[O4Q3qQ47O1S5TO3S5Uf!uK$1!$9r/f0!#p[$0Q!#vT$!#vP5o!#vP&V!#vP/V!#vP8!#|j,!#vS4!#v9D!#t?+g03[ZS5W!sM;!$%H95O6S5X!#stJ!s+$H!s+$!#~t-uQ5<Q25Q1`Q!#sM4Q1Xf3!#~b-!s$%f!~D$!x#+!#s[/!s+$>f0g02\]S5Y!#sf+f!#z{+f5O5!#s^@g03\>S5ZQ5U!#Pv$[e!u1$!#so%O7Q2IQ5U!y>&O3Q1<Q!sT$Q4<O2S5\!uJ&!xn-!#u6%!st$]!$/c$5]!xz'5ZQ5TQ!s>$!#>C,32f2!#>,'f0!sw92O2S5^!sw&^!sw&fTf3!yw532!yw'_!yw0_!#}I95;Q!#wJ78O!#wJVf0O1!u_'^O2Q5Y!ub04f4!ub-n!#>f&!$2N$Nf0O1n21!s<'211000!s'$!sF%!w^%!wM$\!s}01!#Ah<]GS5`!$LMbUO1Q3cQ3dQ3e!s7-!$54%!'0&&nO2S5aQ!$Kp3Q3m!s[+!sS'!#@J%!{\'!$L3$Q3oO<!$,lC!#~~@eQ3~Q3!$,$&!$+~;5a!$+n&O4!uN&!$Nc$3iO1S5b!$NK/1!',k$5cO1S5dO2S5e!u\9!u<'Q5bQ5d!u[&!sX%f!uPc3}Q!$ME'!sy%g!u[De!u[,S5hO@g03^WS5iQ46Q47!w['g03__!$K\>S5jQ49O4!s]&3cQ!s7&S5kO2Q!yva3cQ3f!wI,3f!wA04O1S5lO2S5m!w9B3fQ5l!w9'!sX$n!w9p!sy$o!w9Dm!yn5fQ!yf'5l!x%&p!uC:!u:$5n!yV&!yKe5oQ3~Q!y@Fp!u,,O@Q5iQ5k!x\'f!x\'!xYd2Y!#3L,Y!#3G+W!#3B%q!#3B9YQ1W!#38&W!#33nh!#33Iq!xC-5h!v?%!|Q&Y!v<'Q!{rgb!v?,!s2$!#6`+!'@|'5r!vL&s!yZ:bQ5r!{n'r!vLn!{n&!sy$!vTHs!vT<3b!vTo2U!ym-U!vT,R!vG&t!ym:UQ1RQ5@!yemS!v7Jt!ye=U!yepcQ3g!#6Y,g!#6Y/SO1S5uO2S5v!#6YBgQ5u!yi'!sX$w!#6Yo!sy$x!vUDv!#6Y4g!#6Y+!#;\&y!uC:!u:$5w!#6Ylx!#6YIy!#6Y<g!#6Yk3cQ3h!xY-h!xY0\O1S5zO2S5{!xYChQ5z!xY'!sX$|!xYp!sy$!|0E{!xY5h!xY,z!xY&~!uC:!u:$5|!xYm}!xYJ~!xY=h!xYpiQ45!v7'i!v7+3j!v7%60!v7:!$m#$p!v7l40!v7I60!v7=i!v7/S!#\zR9fQ!#Z%$3!%+</3!%+<0S61O2S6!#Z/;!%+B'S63!#Z22X!#Z2TS64!#Z52W!#Z5,!%+v5S65!uu&!'GPDQQ62!'GQS!vJ'1qQ62O1Q1r!s-&s!s-&t!s-$O?S66!#jp&uQ1v!sD&!'<:8!sC&!'855!s@&!'@~0S67!$Jn$m!u]Fp+038!x8%!ub$!'050!uE$!ug++038!'0;,!sC,!s?$!&;/$G!s3%!%y}$R!sL'!%>2,!&]v11o!&J&$g03a3S68!se&!&J2&1!%Ui,!sC-!&hI%!&v%/!t7$!s<&J!tj+!&mI,!tX3!&i44!zb%!$1P@!s$%!yWGS!|@&9!|@09O!#cC1;f0!w<6;!w</:!w<2<!w<';!w</;!w<2<!w<E!vr&;!w7?;!w7?<!v{/<!w76<!w7D>!w7J!uv-=!uv'<!uv/<!uv2=!uvL<!uv?<!uv?=!ub/=!uv6=!uvD?!uvF!z,GW!z,&=!z,0=!z,8!vg'?!vg'>!vg/?!vg2@!vgL?!vg??!vg?@!vS/@!vg6@!vgDB!vgH!u['@!u[2A!u[L@!u[?@!u[?A!uG/A!u[6A!u[DC!u[D!yBG[!yB&!&B'/3A!yB8!vL$B!vL2D!vLLC!vL?C!vL?D!v8/D!vL6D!vLDF!vLF!uL-E!uLLD!uL?D!uL?!&<|-3E!uL6E!uLD!&=>@!xpI_!xp&!&AI/3E!xp8!v='G!v=LF!v=?G!v=?H!v%/H!v=6H!v=DJ!v=D!td7H!td?!&:x-3I!td6I!tdD!'N`@!wyGc!wy&!&?6/3I!wy7!uU5J!uU?!&6r-3L!uU6L!uUD!'L7@!tB6M!t-/M!tB6M!tBD!'Ke>!voGg!vo&!&<:/3M!{j8!u31O!tw/P!u36P!u3D!'I<>!sn,Q!t&6Q!t&D!&6T:!v5Ik!v5&!&9V/3Q!v58!t_$S!ts6T!tsD!'F8<!sl,U!slD!'EY:!u_Go!u_&U!u_0U!u_=W!t]D!'B{:Q5S!'W$2r!tY+!tT%X!tT0X!tT2S69O8S6:!v:$F!&mZ%1SQ69O4S6!#Ny$GQ69O1S6<!s4$R!&nM%!#7YIXO1O2S6=O7S6>Q!#5y7X!#3J'S6?!~12frO3S6@!x%%!tj&2KO3S6A!s:'!v[1S6B!v^2ft!v[:S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2g03bS!x_05Up+03Y!w,-69fMfZ!w%$`Q1ap,1S!$/n+38!}/$5[!$&K4f2!sK%2!$%F%S6J!$#a$f!s3$KQ5Y!$&-3f3O2S6LQ3;f3!s]+M!$%|5!+/u$2S6NO1S6O!$&#+6N!s>%P!$0{A1uQ4^Q3rQ4aQ!%:^%_Q1uQ3cO2S6Q!s:0!xi&O2S6RQ4`O3S6SO3Q4dO2S6T!sn:bO2S6U!s:'c!s^&VO3S6W!sa&X!#]u&!%1L$!%&&0!s+$!#^,%f4!s<054f4!%5=,6Y!s5/O4f!sj1!sp4OQ1uf4O2S6ZO4S6[!sd/!t8+!sV-tO4O4O4!%'Nw!%5m&5c!v~%\Q4T!s<'zO2S6]!#`K&!sn@6]!%&6+6\Q4kO3S6^!%'@+6_!%'@+!u4t]O2S6`Q4TQ!t|W`!%P2&7O2S6aO3S6b!u/+!u+C!$8?9!tLAb!ty$\!tyH!vq,!%/Y'VO3O3S6c!sl$`!ty6!$9a86O6S6dO8O8!$9cNi2P4__x4!s4$P!$9q5!#4E&f2f3!#3v$3Q26f!&KO'Xf0!$1>+O2S6eO2S6f!#FO'af2!{r%gQ3;f4!sb%37!#B^%2!%z:%f3!s:$f4O!%;#&4!%/L%!sz$hO2S6i!+0'$f7!#7&'!s+/!$;&6P!s+$>f0Q5Y!$`\,p,1S!$;:,5f8fbO!v@%:i2Q!%:\$49!s7$Qi2R!s7%5!#i9$R!s+$!$7]%i2S3Hi!$N@$S!$7b+!vH$5YQ5Y!$7K8S6j!$OL,!$7N%!sI,Q2MQ5[O1S6k!$<@/g03ceS6lQ5!'^O$37O3eQ!s6,2KO3e!#7r5X!#7r&mO1S6n!#7r,m!s>%o!%Ej6ZQ!%M5$!#dy&1[O!%F^-Q!v+5S6pQ6nQ!su9!%>6+!%R/8!%Kt\4Y!|qG4VQ!~[%qQ4TQ!%D$,!%C}H!s]&!%CNJ!|W1`f1!%C='37O!%C6&!s:&1!#4I%r!%Bt8>f0Q35!wK']!wK7i2T!zb&!%?[$Ti2U!s7&2!s7$U!wm1sQ!&+?+2KO2S6t!tJ$eO?Q5SQ6;Q6Ig03e0!#@<0Q69fI!#@8$!$C|$0O2S6u!#@$51!#30$1!#?I'v!|#&!z,$wQ2M!sX&!&,l31Q!+Du+S6xO2S6y!#@w+!sU-1!+?W0!+IV-PO1S6!+?c5S6{O2S6!&;-$1f0Q6J!|<6\!|<'}O1S6~!|<-}!s>$70!%BW>!#A,46QQ6V!#@\%!sB4!#@N,6RO3!sM'!#@E=t!#?d'!#?$&3!#?n/6Z!#?U1!#@G,!#?J~11!#?J&71!%D&/!scB!%BO,71Q!%CV/!#=3w!}~$71!#=3M71Q5:O3S72!%X7/!tn,g02\9!vmm!#4]&!#@E$6xO2O3!vpZ!sl,{O2!%F;-6!#>dP!#>\$Q!#>S43!~I,26f3!%F='!#=o%6r!#=h/5>O2S7!$Yv$!&?b&26f2!u[$!#?E1!u$$2O2Q5Y!#>-L!%1g-!#=w+8p,1Sf5faO6!#6:4!#5p-!#=^,6K!$N:&!tt$6y!u?$3;f4Q!#3G+!$N?80!$N?B6pQ6sO:Q5SQ6<Q6HfE!s1$>Q6Gg03fMS74Q1d!#6z+!#S2?6=!#PJ,!sP+!#PO+!&:7/V!sh+1oO2S75!w&'[Q25Q6JQ!#PD&6MQ6OQ!#OKF!#5G'6X!s/'T!#4n-S76!#N8?5!#N825!#N8,77f2!#N8K5!#N8%5O2S78O!sp29!t826Z!sF1:!s5/!#6%F!#Lax!#6;$!#LVU71!#Ja&e!s/'!#7>$SO2Q3}O3S7;O3!#6\~1uQ!#K{$!#6\R7;!#57$!#MI'!#L[D7O6S7<!#L[R!#4u$i2V4__x5!s4$V!#C00!#570!#Kz&!#L=/4!yw%=Q3;f5!#Kp+!|f'Vf2Q1nO2O2S7>!#5c0if5!#5c'5Q1Vf3!sP&f4!s+$8!#LGQV!#LM0!~E,!#5Y'!+]o+!#L\/aO9!#5_L!#Kq@!#Ki1!#KT$!tY,75O3e!$Z1c4TQ4e!yj'!$8s:1!+e=,!#QF&!$9,&!w;$!$WW'!sH/eS7?!#K{<!#Lr&!#pU+p+01K!#LwB!#LtM!#Lw6!%jt[v!#?@I!~~&x!~v&@!#?F%!#M&R!sv3eQ7@!#FB$!#M@R!%i`Bf!$aU$!#MP47>O2!%iCCG!{o-!x6/M!$el/!x6/T!s+$!#ML/fA!#M3%?Q6Ff=!s1$@Q6Eg03g[S7A!#q>/Yfrf9g03hiS7BQ5UQ1l!s='ZQ1uQ!#MK$6vQ6wQ5ZQ1lf2O2f0Q6Jg03j8!#gA&!$<y4f3Q6~Q!#KI6p-0!s%/!#4v+!yu4!#</354f3!#JQ,!%r@,!#Jz'!#K2,t!#Jf~uQ1\O2S7C!#Fo/S7D!#JdMC!%ge98O2S7E!%q\'!{S5!$r<:X!s@;6d!s@;7<!s@;!#:o98O6S7F!s[<!vm9!v5[7EO3S7G!uz/!te:9O6O7!s$+!$tsSi2W4__p!$oC$Wi2X4__p!%j'$Xi2Y4__p!#bX$Yi2Z4__p!#='$ZS7H!{6<!#<t$!$xy-!#Jm$25f4Q25f5Q25f6Q25f7!#W@'!%0t%!#Kn&2!#KP%I!#<e$!#=<$O2!$v0B!s+$W!s+$X!s+$Y!s+$ZS7Jf0!#XT+!#HR'8!tA%8Q3H!#>N$K!sK-[!sK4N!sK%L!sH&!&ZL'f!zw$M!sL&S!tz'S7N!sr'X!sr4A!sH%O!sH'S!sH4=!sH%!&\&$!#s{$!sC,!&7K$7Q!#Zv&!'Md&!&a349!#YW/7R!vn%S7S!sp$!s]$!#7W$!%yE48f5!#?nB!vN-bf3O2S7TQ3;f3!s~,!sG'!u7$!#PP'!u7'U!sg-!uy'!sK,!uy&V!sK-X!sK4!vh&W!sK&!#v:&!&:f%7X!xf6!sc,!xf&Y!xf6!sK,!xf&Z!xf4!ug$[!sL&!xf+!s$'S7\O2eO8!#C2-KQ5Y!#9G%4O2!#QWJ0!#QW1O6O6Q5SQ6AQ6!$Q7$!w$'Q4!&,i%4<Q6tO2O2f_f1f7!}E%!$zc&!sl%Q6Ae!sl$BQ6C!sl+!#DI+!sq-!vF%!sq$3!sq9Be!#}'$f_f1Q4?!sE1!#Nn$!s$,!wn$:!s+$;!s+$!$#_S!$$?$7]!$8;67]!$3w&6F!wT,e!$'_FrQ69O;ei2[3BG!+u7$[i2\3BM!#q0$\!us%n2!#V3$010121!x-/i2]3BMS!s3$]!sSE^4BagF!s4$^!sTE_4Ble!#o2$_!sTE`5Bpend!s5$`!sUEa3Btl!s3$a!sSEb3Bar!s3$b!sSEc3Bsc!s3$c!sS'1!sS6212N!zM$6Q67Q5S!x~&Q!+3iDp!$[V$O2S7^!'x/&!s;/_!+%E-Q!+&#:!sW-`!+&,'!s;-aO7S7b!so/!#O,+!so-6!sS$c!zh'1O2O7S7d!s^$Z!tO&!'rP5!t7'6S7e!sR$\!sR$!sI$!sE-4S7f!sE$]!sB53S7g!sB$^!$[|T!sk+<S7h!'FN0!$_Q$!v$'Q61!sT-5S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2Q!#^f-8!x9?7^Q7_f9!#>}'!#8\+!#^f/!se+!#T~+!xs/8!wp%o!~R'!#^u7!#mg4<!#mg%7pO1S7qQ!#mg'7!&pl$7r!#_LG1!#mp6!#m]'!#mT,S7s!$/Y9fO2S7t!#n1,SO3S7u!#n4E!s+46Zf6!#_V%6O2S7vO4f6!#JW,6!sT078!sC2!#__,w!#`e,!#K,&2Q5!#nm{!$/%/2Q1T!wK%!#j{H7xQ3~Q!$-x-7y!$-x}9O2S7zQ4TQ!tnP!#Ih%z!#TG,C!#a2~!#`]-zQ5:!#`]1!#ajGz!tkL!uwACg02IES7{Q5:!tN'!sw'7F!#ah$!#ajT!s+$Vi2d4__x6!s4$!#;A$!#ap7uQ1`Q!#aX/6e!#C;&|!#40$f4!|F%}Q3;f6!#a}2!$-h$O!$/H/5Q5>O2!&6z$!s7$6Q6hO2f5!s~%~!#@3$f5!$/^%4O2S80O3f:!#b47!#LU<!#b:-d!#Y;'!$/g/!'&r,!#5u,AO1O!'GA,!#bR1?p+01\O;!#Ig@!vr$!#bW^!#7i57^O2O3eQ7?!#7C57!#7C%81O1S82!#7C+!s7%3O2S84!#7F;!$-Bk!|hA!&E=$!&S$/!|3,W!&QzR3;!&X4%!%\h$\!$,H8>!#;j+u!#cvC82Q!vD7!#cv1!#U%<!#;,?7t!$%w,!#:B'!#:@C7vf8!#9j,8!sC'OQ1uf8O2S85!sG/O4f2!sl1!sO$7O2S86!sp2!#t@66Z!#^k38Q78!#KX$S87!#fRZ!#Z68:O6S88!#euG!#;/'H!{O%9!$@^&MO2S8:O3S8;!#f}1S8<!#:sY!t}:;O6!tzG6\!#93'!t\0=!t\q<O6S8>!#iRP!&Ux'4O2S8?O3S8!#jU4S8A!txq=O6S8B!#<fI6a!t_2S8CO7S8D!tbq>O6S8E!#=jA`!tW2FO7S8G!#=p_4xQ7{Q8@!#=k2!#6gneQ4TQ57!u,+H!u{;?O6S8IO7S8J!#p:Z!&\P$!#p:/S8K!#@/&!#@5^!#@,$i2e4__x7!s4$ei2f4__x!#[t$f!#8a%B012W!s+$X!s+$Y!s+$Zi2g4__p!#@u$g!#7_M1`f8!#@'%7Q3MO!&\G'8LQ1`f!,Q>&7Q5>!sB-MQ1`f!'C4%!$J6&!#@d$!sI+NQ1`f>!sI&8!$A:-S8OQ1`f@Q1af8!s:+P!#AC%6!st&8O2S8!%eC&!&fA+8O2fCO2S8R!th+!#Bb,!$Y0$!#sc/!s+G!#B2He!s+$f!#<^$!s+$!#h#5!s+$gf!&gQ$aQ7R!#c~%S8SQ35Q3<Q3DQ3K!'D&,!$Kh,!#T6%!#Bm4!#C;/>O1O2!#>%+gfofwf{p+01@p+01Y!#RV$E!#>>9!#u~5p+02?!#v%$7bQ7n!#TS4!#Xn07`Q7a!#TI/X!#TI6X!#C^,W!#YK/!#TD$8T!#TD?7qQ!#SmR!#SL4!#SA-!#T#%Rg02TUS8U!&h%$U>!si$WO2S8VQ4`!#sp%!#SfU!#vo+!#Sa5!#S:/!s+/6Z!#Sn:!$5^0!#?sB!#R3~11!,p[$2S8W!#R8Y8WQ!#tl0!#R,{8W!#R,X8W!#R,iEQ7{!#:0+!#R$k!#8q$!#8U%!{k8!#Q_$!#QV&7!$&U$!#Pt+f4!#PizX!#Pi0r!#PiD>p+01X!#Pi~Q5U!#4127`!#Pd$!$4J`hQ4TQ4h!#O@'!$4J=WQ1W!$4@4YO1!s>$e!#NB<!$43&B!#6Y+q!#O8~!#O8G!s/%8!~p$8VQ4cO3!#6-%!#ON:!#MYD!#K|D!#JhD!#I8D!#GvD!#Fgh?!#FgI!#EXKy!#EB1X!#EBl!s+$!|C%!#E2A!s+$!#E&N8LQ8MQ8NQ8OQ!#C^+f8O3Q!#C=,8Q!#C1~!#C1Q!#B|%@!#B|_r!#B|,X!#B|,s!#B|,U!#B|W;!#B|%dQ7mQ5PQ1!'yR/!#t>%8Y!s>$RQ1dfR!#t91f0!#t,%!$}o-8O!$}o18ZO7i2h1z!xa$hS8[!t;&!ua,8[g01=7S8\!xX$!tA,p+039!tD;!t>+O2O!#LL$hp+027!'/t/1JO6!sr,8!#vK2!w5-W!uq2O7!s7$`Q4[!#EU$!%Po+2O2!vO'A!#Cw$[\f1Q1ZO2Q1R!sq0:O1f1O3!$&_'2000!{K$!%U+$U!&}^/6hO2!uX$O!$4n$hg03kEp+03;fT!$W85!t83O2Q1Zf2fDf@!#ci5:!#ci&]O1S8^!#ci,]!s>%_!#cfn!'6w+!#cqY4TQ4j!#4S'`!sVBjQ!$_:0!#d;O4l!#Ow&RQ4mO2S8aQ1aQ4!,3p$!'6tG39O3S8b!}8:!#<<'^Q!w+7!#=2+!'>B,p!#=2D!st;!$J<i!'48+8X!$HMX4~!#7@%!{B'!'2MVr!$H,O1f0O>!#4F5!-&|0f1O3g03l[!sD/Zf1!vr;!{ng8`!zSS8a!z95Q!y{\1!#Bd9!#Q|&g03n2!s-&[!#5,$?6!$R=%Q6R!#BwC!'1x[4W!~;BVQ3~!#Lk+!#Maa!#B5$!#Ma4!tk`!$K%'O7!#AzP!w\,!#9`+f!#Wf$!#@q$2f3!#]F+R!$tq'!#xh$!#@V@!&8\/!#=q-?O1O2f6f5p+01R!&<N/!yg6O5O6i2i2Hi!u%$ii2j1!s1%j!#>W9!#=q-ZO7ei2k2C!'Vp$kQ8Y!#=,&7cg03o<Q!#<f-!}Z-S8c!$>~$7eQ7lg040T!#\01!$4O<p+023!#\</!$Af&!%:p+N!#[lb!$h`9!#Yy%[f4Q6Y!%6h,!s+&t!$vV<!$S9-!#Z9~!#Z9<89!#Z%S8;!#Yv~!#Y>&9!t`H!#tp$!$f~6!%4@T!s+$!%48?1!$sq/1Q6eO2S8!'Rd$!sH%3!$rL+!%3b$MO!$'T13!$'C$4O2S8e!s:&4!sN$!%3lb!#K53!#X|1<!%3q&!~V;!uq$!#Xw^!tO'3M!%2~'!s;+g041fS8fO3!#WXEO!}u,e!#WXiQ!%2X~!%2X;!#|U$gQ!$dTV!s]&!%2Xe!#qG+!#B|'!s:$!%2U<!#Qs+fg!wG<!#Bl5!t-%!xx,8f!t5&eO=Q5SQ7fQ7kQ5PQ2dQ2f!s+$!#9G%!+2@+!$Gu7f0O2S8h!#Cn$!s3%i!#Ok%2Q8\!+F2-!$1Q$S8j!t,+!#Pd$!t0=8hQ!st,!+1Z%fp+01F!#PZ0!sh=3X!#EX&fO2S8kO7!#oe/9!uW@3XQ8kf:!#3n'!sQ,!#oq/!sg-!$4R+3XO2S8lO!$E-N=!#O~&mO!&Pw,8!,JZ$!#p9F!#;N9!${q34t!${b-f5Q77!$/a/!#oR&5!s647:O4!#nn~!#nnF6zO2S8n!#niZn!#~0,!sv$36O2S8o!$|:~!$|:,8n!u%H!t{+8oO!$|:;!${wZ!s+$!${o?1af1!#;y+!#<915!s>%5!#;}$!#}7,4O!$@s,!#<4+f5O2S8p!#<6%!${[a3X!}#/!#<@8;!${U~Q5U!tP-8l!$?p;8!~,'qO1S8r!~0-!s7$sO2S8t!#<\>Y!#3w,a!#<]DrQ!su9!$zA~!$zAMxO3S8u!}?$!#<`58K!$yN]!'cj$0f!w4$v!#<A2!z_-2O2S8w!#XNEW!y~0fc!#XHO0O?i2l2Zi!s6$lQ8j!#:R&7feQ5SQ7gQ7j!$&f3!+H\+!#;N33!vc$6!#Uj$1gf0O1g042o!z$/Q1RO!$q2$j!#N--!$hL+!#:R/Q!#:R58sO!$'9k!s%%!$W\8gO2!$X6+7u!#Wq+!#tD:6QQ4c!$'=`8Q85O4f8Q6Z!$Dj-!#;f$v!$&k-!$D=9!su3!s6%86!%8t0!s?+5!sn2!$'i~!$'iH!$D\%x!#;~Zx!#;~21HO2S8y!#;~~!#;~-x!#;~Nx!$GS0TO2S8z!s4'eO2S8{O3S8|!#<J<!#]hW!#jK$!t4%PO2S8!&K`'!s}`!uJ%yQ8}O3Q7{Q8|!s}38!#y-|!~=>!#>O$5f7!#3`$7Q26f5!$Xi'!sE&7!$y}+!#xh$wO!#T%17!#T%$8!#7Z'!sP$5f6O2S8~O2f7!#7v&1R!%;x$D!v/$~!sc$f8O2O3f=!#?=7!#?IN!#yS5!#?['Q!#?X32nQ!,,E'!$/7%1Q!+`_3!s>%O2!#@14p+01Hp+01LO>!#9R9!#@;j!#8:73!$Y:'!#ULCT!#9;,a!$-#~!$-#5!s%%!#9>8iO2Q6W!$VGT85f:!#8>,:!#8b$2!#811:Q7v!#8P=:!s<'OQ1uf:O2!#8W1!%Y{0!sL%9O2!tH286O!$j6^!$RSL!#3I${!#La&LO2O3S90O!%>#;!tWRB!#7=I8:!tAl!$QiA!%Z<%!t6eIQ8C!sd\!$P}9@O6Q8F!#9eg8z!#9Zl4xQ8z!#9Z$90!s}J!vU;!$Sq;AO6!#Io1!$4fxi2m4__x!s^%mi2n5__x1!#6&$!%%L$!$5'l!s%&!$Rq+0Q8p!#`l,!$Rn+:!#a,0!$Rd+:Q80!s?0@!sX,!%m9-`fBQ1af:!#LU,1R!#<'$!%-S$6f7f9O2!sa$f;!'Dq$!$S+/9O2fF!#<[,!#M7,9!#=0$!$6vR!#<OZm!s+$n!#<[$!s+$!$70HDQ3KQ3R!$70>!#=61>!#M9$!#w++!#=@3>!#T]%91O1S92!#;:,cfgfo!$7L,Ep+01I!#N7$H!#;T9!$7Q81kO?Q7g!#Ok$hQ7iQ5SQ2`fQO!,^F+!s3&!,PeK37O1O8S93!#cW$QO3S9!&RB$JfQ!,KX&S95Q2QO2S96O2S97O2Q5Sg044JS98fQO1g045dS99!s2&7:g048P!#QT+g049\Q98!#P}%Q99!s0&p+01dO3f9f8O7g04:7!s[/2]:!s[C6O4Q5S!ur-97g04;J!s8%!ss,p,3HRLp+01`!#R>$!%MJ-!{G$g04<]S9:!#}2'g04=lS9;!#R1$!%g]%!%Ml%4?;!&jS]f3g04@I!we@!'8[7;!y|'<O1S9=!#[[+!s7%>O2S9?!#At57HQ7Jf0Q7NQ7OQ7PQ!%Bj$!%B5%!%Bo'2<!#H'$S9@!$186!%B@L!%B6%!%Cp+C!t#'AQ!%?N$9O!#6=$!%?P-!#3n$9:!#aq+!wC4!%?hY8Q5SQ94Q96Q7AQ!{S&!y0'+01\Q!%S^$!s@%8fQ!y:55Z!|_J:O1O8!%T/,4AV!s]G;O1f3Q9=Q!x/@25Q!%Im$!%IN$!%I=&!+||0!#4K3@!#Je&!wL%!vr$!xv+!xZ`9A!t[$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!ty$!%EP%!ty09>!t`,!s$,eO:!y24!wEL<!wE$!%F,e95Q2Q!%E?,b!%E9-26!#5r%!u#$f>f1p+01Z!%ED795!%ED&!sM&Y!sM7O!%ED&7he!$E+%!$G$$1!%D^&7o!,RX18T!&oq7!$Ez/!s='!#vH-!#a#$!,=T38s!#;7+!/QU$9BO!,8#2!s9$1aQ2m!#a#,!s$%!u>$hp+01VQ7cQ8cO6Q7ieO!%Gs1!&s+Vp!%=o@?eQ66eQ5S!uC&1v!sW+!&s18!sE+!vF,S9C!sE'm!sE+!&s8+S9D!&s4$!t5$9CQ9Dp+02ap+02`!uO$67!ua$Q5SQ64Q65!vt$3Q1uQ!&wl,g04Bd!&g|&fX!#Ug+52!&x#$f3fDQ4@Q!#?-$E!w<'2O2S9F!~w'@!/Gu$!#8K%f!$Na$9G!#S7:Q!#E<-!%`N>6Z!#cQ/1Q5!#PkE!#_{V8uQ!$vX/9H!#J~F57!$|m37O2S9I!$v8'!&&'4!tm;!t@ViQ1uQ9I!+S^+!$K1U!&%7<!#]f$8vf!#Hd%7I!#3&$!#^#+!#n?$9Jf3!#HL'!#v>$WQ1Xf4!#HT&!#4A%!$Ky8!&$m3!#8H3Q27f=O1f>f:!$>P;!#Eu%i2o5cstr!&84$o!#8j/9EQ!zn3!z_A!$1<UW!#Pk+!%4dC!x3$[!%4M1f0f>f9O2!u]A!uTg!#v3W!|QF!$`N+9K!v++9!#udI!z;'aQ8vQ2=!yl%9J!#u59f0!y1,8!$2\G!vR0O=i2p3Haw!tJ$p!s+$<i2q2H!#S}$qi2r2H!%T$$!%T[$!#=+$!'mq$2fEO4O4i2s3A4!uA%si2t3A4!uT%ti2u3A4!&0_$ui2v3A0!ut%vi2w3A3!s3%wi2x3A2!s3%xi2y3A4!{K%yi2z3A!+jl%zi2{3HFM!s3${i2|3Hag!s3$|!#:d$i2}3Hms!s9$}!s+$Ni2~3Hg!u0%~i303HsopB0130!%VrC315Hfill!sU$1!sUE23Hf!t7$32!sSE33A!#W\$33!sSC!s+$}!%XD>!sL+4!sr7126!sL15!sL=i341epB2134i353MHm!s3$5i361!yZ$36i373HI!sp$37i384HOUT!s4$8!s~+0!um;95Hstrm!sU$9!vDE:3HPB!sS$:!sSE;3HHD!sS$;!sSE<3HPV!sS$<!sSE=2HW!sR$=!sRE>2HS!sR$>!sRE?3Hs!}%$3?!sS?!{-$3@3Ho!zJ%@i3A3Ha!{-%A!w;EB4Eout!sT$B!sTEC3E!&Qb$3C!u8ED2Lh!sR$D!sREE2L!uc%E!sREF2Lw!sR$F!v7EG2HC!sR$Gi3H3H!%eI$3Hi3I2MF!s2$I!t?EJ3HAG!sS$J!sSEK3HR!z$%K!sSEL3HR!tn%L!sSC!wcEM2Z!xe%M!sRC!s+$l!sxEN2Zs!sx$N!sxHk!ugEO2C!xV%O!sREP2C!xV%P!xVEQ4HGR!s`$3Qi3R2!%jm$3R!t4ES2!%jl$3S!sRET4H!%jl%3T!sTEU5H!%j>&3U!sUEV5Hlen!w6%V!sUEW3H!%j@$3W!sSEX3H!%j@$3X!sS'!%j@:i3Y4Elb!tV%Yi3Z3Eh!s3%Z!yGE[3Ew!sS%[!sSE\2H!}E%\!sRE]2H!#8:$!%oZ'10!u6;^3WhspB213^i3_2P1!s_$_i3`3P12!s3$`i3a3P1!s@%ai3b3P!#<`%bi3c3HDI!s3$ci3d1X!s1$di3e1!#::$ei3f2m!sb%fi3g4reg!uk%go").
Qed.

End Walk.
End FXG.
