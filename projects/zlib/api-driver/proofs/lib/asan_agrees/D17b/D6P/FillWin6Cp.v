(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Cp () := KReplay.lz_vm "#$`EC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6P:FillWin6Ap2RI!spj4CSTL!srj5LREGS!w'25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yb>Z01C!w^r;cs_avail_in!t&s7ds_strm!ud>t!sB<3pow!v%@2!t}s<ds_lookahead!x'82eq00C8!tEUPropExec4getrK!}VD!~k-!tL-4True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2zw!sjZ!{k&Mem5fp_sp!|`[2DP5DPImg5psegs!t\d4fp_S!z'=add!t1Y8DSLayout8dsl_SIZE!tyhW!t\cp_window!ui=mul!|Ps9ds_w_size!yThPV!u|b6p_prev!t[hHD!t[ehead!#4dvhash!w=i7fp!#7Y$!ubd!sl^Z!{''z!|ak5fp_IN!t]b5zp!#;kh6ZIface7arr_lenI!#;+>0!yFs8cs_input!t#g!w$'!uL$wf_wsr!wrhwf!tlwhsr!s}s5wf_ni!wjs:cs_next!#Bri!u#3ai!s|s8wf_inlen!#9e<sub!#CU?3!#BP9x00I!#BPT6CatSim6msteps!#C;amkst!#J8^6Segs6p7s6p_rom!#N;;4bool00C!sF<andb!w$=ltb!zGs=MIN_LOOKAHEAD!tg=neg!tg>eqb!~tY9!#Eh$Tac6reg_inK!tP<list!#R~-!sF81K!wAA2!#AGw!#Bf$!#Mruprev!s~w!#@5i!#;,%3arr!ttwwrapC!#3:67f_equal!u9m4par!#:wd3z!#3M`!#V_,3FRM!t^Y6MemRel6mapped!sj`9!s7$_ou!uLk2LF!x?83not!}p<!#]H&2!#MHbdsl!#F3$!tQ75proj1!t1b;!t1$calars!sqg!#3`$A!sqb9dsl_prev!sohheadA!#H7a;z!vFd!sq'9zsl!#Fm%!{Q_4cell!zA<3na!#9r>!sE$1!ym86eq_ind!#<%;7add_0_r!u|b<zsl!#`t+!{F<2!#59cAszwrap32_u64_zero!uQ<>pow_pos_nonneg!#D+7!#^0$!#d\<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uI$!#it=!#>d$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#D>=!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#g+72eq!#FFC1!t:A=!t:0C!{6<4find!#=$8iff!}L<6modulo!#3SY!#hS+6!#3S$!t6<8ltb_spec!{l<8BoolSpec!#3J=8eq!slB7reflec!|]$!sI'5Lists7ListDef6Forall02I!#9[X!uj%8sidecond00C!snac_denot!#N3b3mkE!#OZ;3app!t/c6NoVal!#lKd3fam!ucdF0'K!x,i1K!#~y?5Instr;branch_!sX$5K!|;c4e!#69$!sni2!v$j5!v$T2!u8j;!snj<!#4uc2e!#6B88!#D&$_r!#]2^3rdn!#M1C1!$-I:?!s<26BvBase=bytes_le_to_Z!#G__<cell_read_at!#<\H1!#9O<of_na!#~q<9mod_small!#:r5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!x~9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#;a;3na!#E<8!#AU13!t569SatDivModCZ_mod!#I?%!s,&K!#@P?!#IF/2!ynD5Psatz06!sOK!sxL4!uq>3Pol!#E87!u>;!sR7!#Jx+3!sD@!#I@F9!sJF3!#@qB1!#@%_9scs!#@&h=!t^%_o!}{$!#GP73and!#;Xk3!u#c7pins_ok!#Nq<prod00I!t~i0K!t6A!#NFE4!{lK5!sOK7!tCE5!#<^dvv!wrc8vb_goals!#gie;Lmatch!#u}%b_range!s~r2wb!txsp!txzpb!xOd3vf1!xPdf!xP'!~5crg!so$!#O`_6region00K!slg!#7I`7flat_ok!#O_<snd!t0`6sok!t/@fs!#8mc8!w]&!xNd;symex!#Z-$!#qsjfwC!tec4RVal!yD`9sym!$Mc%1!z{asentry!#:XZ!t]5!#XL`3run!xcd!uH$!t]%!ze<6length!$6|=N00!$H;@;bv_unsigned!sPA5bv_eq!~7aregs_ok!}rb_r!$Gu[!#64,chang!#yvZ!sn-sr_pins!uJ`5sr_i!#5%ainv!vyc4s_pc!sh`9mem!#H+^!v-+_log!#hK9x!$VAW!#5]69LREGS_via!xtc:!$2;$_sub!#LQE7!#sq75False00".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap1 : ds_wrap ds = 1.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6p ROM.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RI := (FillWin6Ap.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6Ap.CSTL ds).
Local Abbreviation LREGS := (FillWin6Ap.LREGS S sp ds).
Local Abbreviation LF := (FillWin6Ap.LF S sp p ds).
Local Abbreviation moreof := (FillWin6Ap.moreof ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6P_LO <= x < IMG6P_HI -> False.

(* [comment removed for export] *)
Local Abbreviation RI_updW := (FillWin6Ap.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZ := (FillWin6Ap.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transport := (FillWin6Ap.RI_transport mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation RI_lookahead := (FillWin6Ap.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6Ap.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6Ap.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water := (FillWin6Ap.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation zst_keep_S := (FillWin6Ap.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6Ap.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6Ap.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6Ap.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6Ap.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6Ap.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6Ap.CSTL_set_window ds).
Local Abbreviation RI_updPV := (FillWin6Ap.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6Ap.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation CSTL_lookahead := (FillWin6Ap.CSTL_lookahead ds).
Local Abbreviation CSTL_ins_h := (FillWin6Ap.CSTL_ins_h ds).
Local Abbreviation CSTL_insert := (FillWin6Ap.CSTL_insert ds).
Local Abbreviation CSTL_set_head := (FillWin6Ap.CSTL_set_head ds).
Local Abbreviation CSTL_set_prev := (FillWin6Ap.CSTL_set_prev ds).
Local Abbreviation LREGS_via := (FillWin6Ap.LREGS_via S sp ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P20 & P21 & P22 & P23 & P24 & P25 & P26).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6Ap.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 112) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(* [comment removed for export] *)
Local Ltac cellZ HRI acc name :=
  pose proof (acc DPImg.psegs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lc_small : forall regs m s len,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 9 = zw len -> getr regs 10 = zw (ds_lookahead s) -> 0 <= len <= 65536 ->
  ds_lookahead s + len + ds_insert s < 3 ->
  let s' := set_lookahead s (ds_lookahead s + len) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x218)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) m' s6p_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s + len)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s len HRI HW HK HL H9 H10 Hlen Hsm s'. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _). cellS Hz dsl_insert C5932. trim.
  run 15%nat [true] [RVal (EVar 43)] [(9, EVar 41); (10, EVar 42)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65537)]
      [len; ds_lookahead s; ds_insert s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [rewrite ?(szwrap32_small (ds_lookahead s + len)) in Hms by lia; exact Hms|].
  split; [apply RI_lookahead; [exact HRI | exact HK]|].
  split; [apply CSTL_lookahead; exact HK|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. rewrite ?szwrap32_small in A10 by lia.
  split; [rewrite A10; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Definition ILREGS (regs : bvmap 5 word) (s : deflate_state) (str : Z) : Prop :=
  getr regs 11 = zw (ds_insert s) /\ getr regs 10 = zw (ds_lookahead s) /\ getr regs 15 = zw str
  /\ getr regs 12 = zw (ds_hash_shift s) /\ getr regs 13 = zw W /\ getr regs 14 = zw (ds_hash_mask s)
  /\ getr regs 16 = zw (ds_ins_h s).

Lemma lc_big : forall regs m s len,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 9 = zw len -> getr regs 10 = zw (ds_lookahead s) -> 0 <= len ->
  ds_strstart s + ds_lookahead s + len <= 2 * ws ->
  3 <= ds_lookahead s + len + ds_insert s ->
  let str := ds_strstart s - ds_insert s in
  let s1 := set_lookahead s (ds_lookahead s + len) in
  let s2 := set_ins_h s1 (arr_get (ds_window s) str) in
  let s3 := set_ins_h s2 (update_hash s2 (ds_ins_h s2) (arr_get (ds_window s) (str + 1))) in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x218)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x278)) : word) m' s6p_rom)
    /\ RI m' s3 /\ CSTL s3 /\ LREGS R /\ ILREGS R s3 str
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s len HRI HW HK HL H9 H10 Hlen Hsl Hbig str s1 s2 s3. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_insert C5932. cellS Hz dsl_strstart C172. cellS Hz dsl_window C96. cellS Hz dsl_hash_shift C144.
  cellS Hz dsl_hash_mask C140.
  pose proof Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  assert (Hcw : cells DPImg.psegs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply (wf_wb _ _ _ HW). rewrite <- Kwl. exact Hj. }
  clear Hwin. pose proof (fun j (_ : 0 <= j < 2 * ws) => wb_range (ds_window s) j) as Hwr.
  replace (ds_strstart s) with (ds_insert s + str) in C172 by lia.
  apart 1%nat 2%nat. trim.
  run 40%nat [false]
      [RVal (EVar 43); RVal (EAdd (EVar 43) (EVar 44)); RVal (EVar 45); RVal (EVar 34); RVal (EVar 46);
       RVal (EApp1 0%nat (EVar 44)); RVal (EApp1 0%nat (EAdd (EVar 44) (ELit 1)))]
      [(9, EVar 41); (10, EVar 42)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65537); (44%nat, 65537); (45%nat, 32); (46%nat, 65536)]
      [len; ds_lookahead s; ds_insert s; str; ds_hash_shift s; ds_hash_mask s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [rewrite ?(szwrap32_small (ds_lookahead s + len)) in Hms by lia;
                        rewrite ?(szwrap32_small (ds_insert s + str - ds_insert s)) in Hms by lia; exact Hms|].
  cbn [fam].
  rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj) str) by (rewrite Kwl; lia).
  rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj) (str + 1)) by (rewrite Kwl; lia).
  pose proof (wf_wb _ _ _ HW str ltac:(lia)) as Hb0.
  rewrite (update_hash_sllw s2 (arr_get (ds_window s) str) (ds_hash_shift s) (arr_get (ds_window s) (str + 1)) (ds_hash_mask s))
    by (subst s2 s1; dsred; try reflexivity; lia).
  replace (ds_insert s + str - ds_insert s) with str by lia.
  assert (HRI1 : RI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 (ds_lookahead s + len))) s1) by (apply RI_lookahead; [exact HRI | exact HK]).
  pose proof (CSTL_lookahead s (ds_lookahead s + len) HK) as HK1. fold s1 in HK1.
  pose proof (RI_ins_h _ s1 (arr_get (ds_window s) str) HRI1 HK1) as HRI2. fold s2 in HRI2.
  pose proof (CSTL_ins_h s1 (arr_get (ds_window s) str) HK1) as HK2. fold s2 in HK2.
  assert (Eih : ds_ins_h s2 = arr_get (ds_window s) str) by reflexivity.
  rewrite <- Eih.
  pose proof (RI_ins_h _ s2 (update_hash s2 (ds_ins_h s2) (arr_get (ds_window s) (str + 1))) HRI2 HK2) as HRI3. fold s3 in HRI3.
  pose proof (CSTL_ins_h s2 (update_hash s2 (ds_ins_h s2) (arr_get (ds_window s) (str + 1))) HK2) as HK3. fold s3 in HK3.
  split; [exact HRI3|]. split; [exact HK3|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (10%bv : reg) as A10. symex_reg HR (15%bv : reg) as A15.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14.
  symex_reg HR (16%bv : reg) as A16.
  split.
  { unfold ILREGS. subst s3 s2 s1. dsred.
    split; [exact A11|]. split; [rewrite A10; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A15; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [exact A12|]. split; [exact A13|]. split; [rewrite A14; rewrite ?szwrap32_small by lia; reflexivity|].
    rewrite A16. cbn [fam].
    rewrite !(wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia).
    replace (ds_insert s + str - ds_insert s) with str by lia.
    rewrite (update_hash_sllw (set_ins_h (set_lookahead s (ds_lookahead s + len)) (arr_get (ds_window s) str))
               (arr_get (ds_window s) str) (ds_hash_shift s) (arr_get (ds_window s) (str + 1)) (ds_hash_mask s))
      by (dsred; try reflexivity; lia).
    reflexivity. }
  fr_weak Hfr.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ILINV (s : deflate_state) (str : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str /\ ds_insert s = ds_strstart s - str /\ 0 <= ds_insert s
  /\ 0 <= ds_ins_h s < 2 ^ 32 /\ 0 <= ds_lookahead s
  /\ ds_strstart s + ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

Definition il_next (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
  set_insert s3 (ds_insert s3 - 1).

Definition il_clob : list reg := [5; 6; 7; 11; 15; 16; 17]%bv.

Lemma il_exit : forall regs m s str,
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  ds_insert s = 0 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x278)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) m s6p_rom)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s str HRI HK HL HIL HIV Hz0. open_fw. open_lregs HL.
  destruct HIL as (I11 & I10 & I15 & I12 & I13 & I14 & I16).
  destruct HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb).
  rewrite Hz0 in I11. trim.
  run 10%nat [true] NoReads [(11, ELit 0); (10, EVar 41)] [(41%nat, 65537)]
      [ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. split; [exact A10|]. fr_weak Hfr.
Qed.

Local Ltac il_fin :=
  lazymatch goal with
  | X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL _, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I15 : getr _ 15 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    eexists R, _; split; [exact Hms|];
    fold X; fold Y;
    (* [comment removed for export] *)
    rewrite (Z_to_le_bytes_eqm 2 (szwrap 16 (pb (ds_head s) X)) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite szwrap_eqm by lia;
          change (2 ^ 16) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (szwrap32_small (ds_insert s + -1)) by lia;
    (* [comment removed for export] *)
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (CSTL_ins_h s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells DPImg.psegs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell DPImg.psegs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; subst s1; dsred; unfold FillWin6Ap.CSTL in HK; first [ (clear - HK; tauto) | tauto ]
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb;
        match goal with K : arr_len (ds_prev s) = _ |- _ => rewrite K end;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : CSTL s2) by (apply CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; unfold FillWin6Ap.CSTL in HK; first [ (clear - HK; tauto) | tauto ]]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells DPImg.psegs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                      HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
        apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
        match goal with Hh : cells _ m HD 2 2 _ (arr_get _) |- _ => exact Hh end
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell DPImg.psegs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                             (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6Ap.CSTL in HK; first [ (clear - HK; tauto) | tauto ]
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb;
            match goal with K : arr_len (ds_head s) = _ |- _ => rewrite K end;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : CSTL s3) by (apply CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6Ap.CSTL in HK; first [ (clear - HK; tauto) | tauto ]]);
          replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply CSTL_insert; exact HK3|];
          split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|];
          split;
          [ unfold ILREGS; subst s3 s2 s1; dsred;
            let A := fresh "A" in
            split; [symex_reg HR (11%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia|];
            split; [rewrite (Hfr 10%bv eq_refl); assumption|];
            split; [symex_reg HR (15%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia|];
            split; [rewrite (Hfr 12%bv eq_refl); assumption|];
            split; [rewrite (Hfr 13%bv eq_refl); assumption|];
            split; [rewrite (Hfr 14%bv eq_refl); assumption|];
            symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity
          | split; [| fr_weak Hfr];
            unfold ILINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ match goal with Hpb : forall j, _ -> 0 <= arr_get (ds_prev s) j < 65536 |- _ => apply Hpb; exact Hi end
                        | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end end.

Lemma il_step : forall regs m s str,
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_next s str in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x278)) : word) m s6p_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) else ((waddr! (AddrP.f_fill_window + 0x278)) : word)) m' s6p_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGS R /\ ILREGS R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s str HRI HK HL HIL HIV Hnz Hbig s4. open_fw. open_lregs HL. open_cstl HK.
  destruct HIL as (I11 & I10 & I15 & I12 & I13 & I14 & I16).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & _ & _ & MS & MW & MP & MH & _).
  cellS Hz dsl_head C120. cellS Hz dsl_w_mask C88. cellS Hz dsl_prev C112. cellS Hz dsl_insert C5932.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells DPImg.psegs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells DPImg.psegs m HD 2 2 hs (pb (ds_head s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead). intros i Hi. symmetry. apply pb_get; [|rewrite Khl; exact Hi].
    intros j Hj. apply Hhb. rewrite <- Khl. exact Hj. }
  clear Hwin.
  pose proof (fun j (_ : 0 <= j < 2 * ws) => wb_range (ds_window s) j) as Hwr.
  pose proof (fun j (_ : 0 <= j < hs) => pb_range (ds_head s) j) as Hhr.
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)).
  set (Y := Z.land str (ds_w_mask s)).
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s) ltac:(lia)) as HX.
  fold X in HX.
  assert (HY : 0 <= Y <= ws - 1).
  { subst Y. rewrite Vwm. apply land_mask_range. lia. }
  apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 2%nat 3%nat. apart 2%nat 4%nat. apart 3%nat 4%nat.
  assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2))).
  { subst X F. cbn [fam]. rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia).
    apply update_hash_sllw; try reflexivity; lia. }
  subst s4. unfold il_next. rewrite <- EX.
  set (s1 := set_ins_h s X).
  set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X))).
  set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))).
  replace (ds_lookahead (set_insert s3 (ds_insert s3 - 1)) + ds_insert (set_insert s3 (ds_insert s3 - 1)))
    with (ds_lookahead s + ds_insert s - 1) by (subst s3 s2 s1; dsred; lia).
  trim.
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - run 45%nat [false; false]
      [RVal (EVar 47); RVal (EVar 35); RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2))); RVal (EVar 48)]
      [(11, EVar 41); (15, EVar 42); (16, EVar 43); (12, EVar 44); (14, EVar 45); (10, EVar 46); (13, EVar 34)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)]
      [ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_lookahead s; ds_w_mask s; pb (ds_head s) X]
      F.
    il_fin.
  - run 45%nat [false; true]
      [RVal (EVar 47); RVal (EVar 35); RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2))); RVal (EVar 48)]
      [(11, EVar 41); (15, EVar 42); (16, EVar 43); (12, EVar 44); (14, EVar 45); (10, EVar 46); (13, EVar 34)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)]
      [ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_lookahead s; ds_w_mask s; pb (ds_head s) X]
      F.
    il_fin.
Qed.

Lemma il_loop : forall n regs m s str,
  ds_insert s = Z.of_nat n ->
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x278)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) m' s6p_rom)
    /\ RI m' (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ CSTL (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  induction n as [|n IH]; intros regs m s str Hn HRI HK HL HIL HIV Hbig.
  - destruct (il_exit regs m s str HRI HK HL HIL HIV ltac:(lia)) as (R & Hms & HL' & A10 & Hfr).
    exists R, m. rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact Hms|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HL'|]. split; [exact A10|exact Hfr].
  - assert (Hnz : ds_insert s <> 0) by lia. specialize (Hbig Hnz).
    destruct (il_step regs m s str HRI HK HL HIL HIV Hnz Hbig) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & HIL1 & HIV1 & Hfr1).
    rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    change (str + (MIN_MATCH - 1)) with (str + 2). cbv zeta.
    lazymatch goal with |- context [fill_window_insert _ ?s4v (str + 1)] => change s4v with (il_next s str) end.
    lazymatch goal with |- context [if ?c <? MIN_MATCH then ?s4v else _] =>
      change s4v with (il_next s str); change c with (ds_lookahead (il_next s str) + ds_insert (il_next s str)) end.
    set (s4 := il_next s str) in *. unfold MIN_MATCH.
    assert (EL4 : ds_lookahead s4 = ds_lookahead s) by (subst s4; unfold il_next; dsred; reflexivity).
    destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) 3) as [Brk|Cont].
    + exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|].
      split; [exact HL1|]. split; [rewrite <- EL4; exact (proj1 (proj2 HIL1))|exact Hfr1].
    + assert (Hn' : ds_insert s4 = Z.of_nat n) by (subst s4; unfold il_next; dsred; lia).
      destruct (IH R1 m1 s4 (str + 1) Hn' HRI1 HK1 HL1 HIL1 HIV1 ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B10 & Hfr2).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn'; lia).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|]. split; [rewrite B10, EL4; reflexivity|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma cond_run : forall regs m s,
  RI m s -> CSTL s -> LREGS regs ->
  0 <= cs_avail_in (ds_strm s) < 2 ^ 32 -> 0 <= ds_lookahead s <= 65536 ->
  getr regs 10 = zw (ds_lookahead s) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_fill_window + 0x2e4)) : word) m s6p_rom)
              (mkst R (if (ds_lookahead s <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s) =? 0)
                       then ((waddr! (AddrP.f_fill_window + 0x64)) : word) else ((waddr! (AddrP.f_fill_window + 0x2f4)) : word)) m s6p_rom)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6Cp ()) [] "#-Lrp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005NS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006XS1B!sL$f1O2g007dS1C!so-2dsf4O4g0091S1Dg009LS1Eg009hS1Fg00:FS1Gg00;bS1Hf!u[&I!ss$=:S1JQ1Ig00=VS1Kg00>3S1L!v,/MQ1LQ!v#%NO2S1OO2O2Q1DQ1EQ!t-$>QS1Pf4O1O2!s:$!s2$Q!sk&!s%>:!t-%QO1S1RO1!s$'S1SO1S1TO1S1UO1S1VO2!t{$?nS1W!wB%@HS1Xf7g00AIS1YQ15!t>'!xW$ZO1S1[g00AlS1\g00BHS1]!sL$[O2dO3S1^!sy$BkS1_Q1Pf5!tJ$3g00Cog00E6S1`!u911!s+1!s%2!sM/!vV&aO1S1bO1S1c!uS,O1S1d!s5/!s9%e!t:7!s/%dO1S1f!sW3g!tk:!sO4h!sO1!tY+S1i!zRB3HFWO<!xW'i!sJ$O2S1jQ1E!s3$Q1KQ!y4&!v+2!ux&kO1S1l!s2%mO1S1nO2S1oO2S1p!wE$F=Q1`Q1eQ1gQ1hQ!taRFp,1SO2S1qQ!{V$GCS1rp,1Sg00G`S1sO2Q1o!yS&Hh!t9\J!{M%InS1tp,1pO1O2S1u!tR$rQ!s:'g00K6S1vQ1Mg00KSS1w!sq$!sT%x!tZ&S1y!t]$Lm!up`g00N4S1z!t],{!t]'!s:&Q!tA+!t>$O:!t>cPAS1|!t>,}!t>'!s:&Q!up'QGS1~!up,20!tU/Rd!tUcSmS21!tU+2!#3x$rQ!s:'g00U3S23!tC/V;!tCcWBS24!sI$!tD%5!y'$rQ!s;+g00XGS26g00YYS27g00Z7S28Q1H!v%'1S29O2S2:!xx'2;!tl$[PQ!y@+Q!vX+!s,$g00\g!u2WS2<O4!u7'LQ1RO1S2=Q!zP/2>!sC$!tH,LQ1TO1S2?O2S2@!ti$]n!ti<Q!t023!sH/O2S2A!s@$!s8'Q1VO2S2B!s}$_E!s}C!w=&`[!v^1C!se$b6!tdIFQ1G!sf1DO2Q1JQ2DQ1OO2S2E!sv$cL!t]FrQ2CQ!sg$2:O2f?Q!#<r3D!tH&WQ1<Q1XfEQ!#:6+8O1S2FQ1\O3S2GO2Q1_p,1SO1O3!sZ9M!sR&H!sR$g00deS2I!#6t%!#<G1kO1S2J!#7~'2KO2S2LO1S2M!t,;!sh%Z!sV%N!t:&O!t:$Q!#6A$!t4-1!#9U,!s8/4O1S2PO1S2QO1S2!#=X,!tX'SO2O1S2T!tU>1!tU+U!tU&V!tU&w!x#-W!u?@2P!sL%X!sh&Y!sh&L!#:&,2ZO1S2[!sn=!u;%\!si&]!si&MO1S2^!tL>cO1S2_!s\&`!tG0!vG%9O1S2a!v0'bO1S2c!v-Ab!sQ%d!s{&e!w]'!v1,g00eBS2f!t2&!t,%S2gO1S2h!w:%iO3!xf<1Q1aO1S2j!s]%k!t7&l!u4,!vR&mO3O2!s$/g00e`S2nQ1=!s%$Dg00f:S2oQ1`g00g=S2pp,2fxfG!tA$;!zk4!#B#<!{%'S2q!yZ/rO!yi0s!t{&tfFg00h>S2uO5Q!tD'0g00iIS2v!#DT$iiS2wg00jGS2xQ1PfE!vZ$jdS2!#<t$lBS2zg00l`S2{!#35$fEO1O1Q1FO2!#FO$!u=A!s%'!u'/!u$1|!u$&}!sq:1Q!uZ3~!sX%30n010!s#$20000fFQ2uO5!yS&!#4,20O4S31!yn00!xe'[!sw&2O2S33!xS$!v&$!#4-$6Q15O1S34Q1WQ2vg00m=S35!vk$nDS36Q34!|6-PO1S37!sx$g00ndS38Q34O1S39O3S3:!vw$oDS3;O3S3<!t],2f1O2S3=Q1XfIf1O2O3!#M?$i201rpB1120!y}%i211RpB0121O2f0!si,GQ!#6<>HQ2HO2Q!#5M3HQ2OO2Q!#463HQ2VO2Q!#3d3HQ2YO2Q!#343HQ!~v$!~n4HQ!~X$!~64HQ!}s$!}B1HQ!|w$!|j5!sa0I!uA:I!uA:I!uA:I!uA:I!uA:I!uA:I!uA7I!uA9Q!~~-Q!~y$!}V+KQ2tfJQ!}j1Q!}e$Q2wQ!}[%IO1Q2yO2Q2zQ!}L+IO!}L02}Q!|,4J!|,-!{p/!{X+I!{X&34Q!zV+!zM%M!zM/!zH/!zC7K!wb:L!wb:L!wb:L!wb:L!wb:L!wb:L!wb7L!wb:!s_/M!u#:M!u#:M!u#:M!u#:M!u#:M!u#7M!u#7!ya>OQ2tfN!yaBM!ya7M!yaEN!yaCM!ya<Q!yaOO!wH:P!wH:P!wH:P!wH:P!wH:P!wH7P!wH8!s]/Q!te:Q!te:Q!te:Q!te:Q!te7Q!te5!y,>SQ2tfR!y,BQ!y,7Q!y,ER!y,CQ!y,<U!y,OS!w-:T!w-:T!w-:T!w-:T!w-7T!w-6!s[/U!tK:U!tK:U!tK:U!tK7U!tK3!xQ>WQ2tfV!xQBU!xQ7U!xQEV!xQCU!xQ<Y!xQOW!vl:X!vl:X!vl:X!vl7X!vl4!sY/Y!t1:Y!t1:Y!t17Y!t11!wu>[Q2tfZ!wuBY!wu7Y!wuEZ!wuCY!wu<]!wuO[!vR:\!vR:\!vR7\!vR2!sW/]!so:]!so7]!so/!wA>_Q2tf^!wAB]!wA7]!wAE^!wAC]!wA<a!wAO_!v8:`!v87`!v80!sU/a!sU7a!sU,!ve>cQ2tfb!veBa!ve7a!veEb!veCa!ve<e!veOc!uv7d!uv,faQ!#sn&c!vY+27Q26Q27g00odS3>fd!#Rr$x!wR+!sH,11>S3?!sH'!#Z\'!sO62VS3@!sO'~!sO2g013nS3AQ28Q1H!sL$1Q29!sn-g015<S3BfdO1Q3B!t761w!sB$!tS0!s?%~!s?%!tC,O!#@x+!xo=hQ2tfg!xoBf!xo7f!xoEg!xoCf!xo<j!xoI!wA'Q3>!ss$!x/8Q3?fg!x&BQ3@!sJ'!w}3Q!wx+g!wx5Q3Bfg!ws>g!ws;g!ws<!u35h!u3Fh!u3Ch!u39h!u3>h!u3;h!u39!y~>lQ2tfk!y~Bj!y~7j!y~Ek!y~Cj!y~<n!y~S?!ss$!wTCk!wTCk!wT9k!wT>k!wT;k!wT:!te5l!teCl!te9l!te>l!te;l!te7!y9>pQ2tfo!y9Bn!y97n!y9Eo!y9Cn!y9<r!y9S@!ss$!w-@o!w-9o!w->o!w-;o!w-8!t?2p!t?9p!t?>p!t?;p!t?5!xE>tQ2tfs!xEBr!xE7r!xEEs!xECr!xE<v!xEI!v`+r!v`9s!v`>s!v`;s!v`6!s{/t!s{>t!s{;t!s{3!w[>xQ2tfw!w[Bv!w[7v!w[Ew!w[Cv!w[<z!|zL3B!tn$!vD;w!vD;w!vD4!s]/x!s];x!s]1!vy>|Q2tf{!vyBz!vy7z!vyE{!vyCz!vy<~!vyL1w!tn$!u~8{!u~1g016Tg0171Q27O1Q!#5[&O1!|D&|O1O1S3CQ29f9O6!so&!#6#%CO2Q2:O3f|Q!$>EU~f}O;Q1Dg018@S3D!$+|-p+01@!sr%!sm&f~O9!sS%9ES3E!#se&!s|-+01@O4!sJ%:PS3F!s8$Q!$$&'iO2S3GQ1i!wE&F!t3+Q1s!s:0!$5O'!#Ed'!s?+z!s?;!$32&20!s?1!$1t&Q23!s?$g01;TS3Hg01<[!vL3dsO4S3I!vi&!uG$!{}%<g01=eS3J!y%$@!sG%f0O1g01>>S3KQ1?O1S3LO3O1S3MQ!sP++01Bf1O1Q!sB%!#u,&21x!yZ$2!wS%!t:%1O2!s$3!|7=p+01CQ2t!t0$!|=Ap+01A!|@6!s>&!|CB!t/,!|F=!sp+!|I7p+01E!|LF!zA5B!zA0!t3%9!tR$!z?:C!$08$!xk%CQ!z,4C!z,6C!z,;C!z,;C!z,;C!z,4Q3HQ!yg/C!yg'Q!y;2E!y;4!y63C!y67g01>`!vU3D!vU++01Cg01?hS3Ng01@CS3O!sTAO8!|3%ANS3PQ1`!sH'p!v},g01BYS3Q!sD<CbS3R!sD<DkS3S!sD'!vO+!#4Z%1S!zV&CO1O6g01F6S3T!sr,2zp!sG-4!u}'f1O3O9g01G?S3U!t'+!$3w&FO2S3Vg01HAS3WQ!s%7g01H`S3X!#6n$YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_!u++O5g01I?Q27Q3V!s+$!tK'Ff0Q!sO0i231z!{T$3f0p,1Sg01I[S3`!$$?%6!sb,E!u+$!t53J<!t%'!vS<EO1Q3NQ!v}+!sP@O6S3aQ!v{+F!v{/EO1O4S3bg01KHS3cQ!x>+F!x>'EO4S3d!{I$aQ3bO2S3eQ3cQ!y-+!sP1f!sP$dQ3eO2S3g!sP$P!sP8h!sP$fQ3gO2S3i!sP$!zs4F!zs/E!zs$Q3hQ3iO2!ux$D!sW=!#3Q&E!#3Q@F!#3Q-F!#3Q4F!#3Q5F!#3Q:F!#3Q:F!#3Q:F!#3QCF!#3Q:H!#3QCF!#3Q6p+01DO3!s$-!{5/!$G0-Q2!|_$jQ3[!#9?+!$2S$5g01Kc!s<,F!|^%kg01M6S3lQ1MQ1nO2S3m!$Ll$Q1MO2S3n!$B6&nO2!s?'oO2!u5+000S3o!sK'!sY$pg01M^S3qg01N:S3r!t&%f1O3pB0000i242Ha!}%$4S3sQ3pQ3q!si'!t'/!sF$tQ!tl&NO2S3uQ!ta,N!ta,O!ta3v!s|&!tL&N!tL,!tF'w!tF1O!tF3xQ27Q38g01N^S3yO1g01OJS3zQ!s3'jS3{Q27!$5:$|g01PHS3}Q27!sE$PfS3~g01QJS40!s;'R5S4!s-$TS42Q42g01S4S43g01STS44Q!sQ&Q41Q!sG$Q!sB$T8S45!sB;\S4!#e|%UGS47Q27!#6W$48g01UjS49g01VQS4:!sA$3O2S4;O4g01W4S4<O7S4=Q!t,9Q!t$$Q4;g01WTS4>g01X;S4?!s<$!t9%MO2S4@Q10Q19O1O3O4Q!s{%AO7S4BQ3KQ42O1Q4BO8g01X^!t7,!tY$Cg01Y@f0f2g01Z2S4DQ2vg01ZLS4EO2S4FQ1!$:C$1Zlf0f2O2Q4EO3dg01[X!ud%f!tF$S4Gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y&$8S4H!su$!$Jj%f0O2S4IQ1Jf0!$J\$4JO!$^D+!xe$4KQ1Jf1!sE$!yW08S4Lf0!|~,K!|~$4!~D$GO2i297__arith!tX$9i2:7__sat27!s7$:i2;!s7&8!s7$;i2<!s7&9!s7$<i2=!s7%30!s7$=O2g01\7S4N!#KU$g01\PS4Og01]0S4PQ1NQ3kO2!$Zc,:O1S4QO2S4RO2Q!#4i$!#Q=$k!s4$!sy$^8!#Dx%GO1Q1LQ2gO1S4S!sB%ZS4T!}<$!sH+4SO2Q1EQ4S!s;,O2!#Fp+!sJ'O3!s:,H!s^'2vQ!sv/I!sv7I!sv%!#HO>N!#HO%MQ2uO5S4U!#HR5f!#HB3L!wk%V!|N&WO1S4X!#HK<M!#HKEL!#HK>P!#HK8S4Y!#HN,1!v+,J!v+&g01_>Q4M!tv$g01_`S4Z!x#&!s<%3Q2{!sG'O2Q4W!vw$!sJ'!ug+M!ug%[!sY&!vp?R!vp&Q!vp&\!vp5zf2O1!vK;Q!vKFP!vK?T!vK;]!vK1!uX1N!uX%^!uX$S4_g01`CS4`g01`dS4ag01alS4b!#<=%Pg01c2S4c!u%$g01d6S4d!{w$6Q27!#D-$6Q27Q2L!s/&!#?@'!s5&z!s51|!s50!#=@'!s5&!$\;&!sT'!#WA&!s6'~!s62!vE$O!s6,!u]'O!u]%eQ38Q27O1!#>m/!s$+g01dSS4f!s0$eZS4gQ3>!sx+@!s0+?!s0'!$]d$!t-'O4g01f_S4hO4S4iO3S4jg01gcS4kQ3;g01hkS4lg01i]S4mQ2bO1S4ng01jeS4oQ!#IX9!s%p_O1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO4S5CQ36Q!zD$kmS5DQ4oQ!sq%EQ1FQ3_!s7$!si$FO4S5G!sU%Q5DQ5FQ2FQ3[Q!vw%!sz%HO1S5IO4S5J!sP&!w`'m5S5Kg01mgQ4Qg01noQ1NQ5IO2S5LO2S5MQ4mQ1FO1O4S5NQ38Q4aO1O3S5OO3S5PO3S5QQ3mQ3oQ3sQ3tQ3uQ3vQ3wQ!#Aa&Q3yO1Q!#AW%Q3|Q!#AC%Q3~!#?C8!#?Z@Q4>!#?J%4SO2S5R!#?@%!#?8+!sfC9!sf&2bO2S5S!sf&O8Q4CQ4G!#>b$!#>V$!#>M$!#>E$!|g$Jf0!#9o&f1!sg$!#=s-f0!}A&TO1f9O2!#=Z$!#=O$!#=D$!#=9$!#=-$Q1Eg0207S5TQ4iQ5BO2Q!s1%4nO2O2eQ!#4-+!sG$CO4eS5UQ4`!x1$jQ5GQ5Pg021;S5V!#46&27Q2nQ3z!#]y$5WQ5W!#6U&>Q5WO1S5Xg021YS5Y!t,&RQ1_!#KK$_O4g022YQ5Wf0O2S5Z!#>9&g023;S5[f0O1!#RG+3O2i2>2bs!vB$>!#6q%3g0248S5\!u5'!#S#2!s/+f:Q!u0$!s@-7!#7R%!sI+0O3!s|%!y}Z!#FBC25BS5]Q4;!y`'!xv@S5^!ts+f0!tl%1!s>$_f0!v8,1!xkB4O!uj,!#BW%vQ2Fg025iS5`!#4a$5aO2S5!ze$cO2g026IS5d!s_,5cg026lS5eQ1DQ2!$iJ$!sC,O2S5f!#Er$!sB2!t@-!#P+$5gO2S5hO2S5i!t8$7WS5jQ22Q5f!s+$ig028@S5kQ22Q22Q4Dp-0Q22O2O3g028fS5l!w}$7!t7$7f!#Mh$!tE%7!yW%9!#G=$f0O2O1i2?1y!sJ$?!sP%S5m!y75Q4D!x{/O2Q5cQ5hg029iS5n!t@&!s%/1K!tL/!s19!sJ$!xm$D!th%:OS5o!tv+;2S5pQ1K!ty&4O2i2@1m!sc$@i2A1n!s1$AS5q!ve$M!tt&1MO2S5rQ5bQ5gQ!tl9v!tlFv!tl/Q!tg'Q5pQ1v!tb,!t]%!tX's!x9%!vN'!xB$tQ5a!yj%;VS5ug02<;S5v!t\,5`Q5`!tT:5v!tN'`f0O1!t>&2S5w!~$$FQ5tO<OBOBO<O6!}Q<!#TS$5gO2!#TP+!s4$!#TP$5h!#TP0!#TM/5g!#TM2!#TJ/!sb0124Q!#9dX!#Sc7Q!#RZAg02<ZS5xQ!#9I%!vo%KO2S5yO3Q49Q!#Rk%!#R`$m!#;y$z!#Rc&5{!#:N-!tPX!#;P&!t5+;O3S5|!#:k&!#:mHDQ4I!$u'$f0!u5$!$z-$5}!#3;$!#Q}&4R!#Q}2!#5@,p+01J!#;2Bi2B!#QK%!#5n$Bi2C!s7&!s`%CO4O3O6O8Q3VQ!#e;,2nQ!#:a-5XQ!#:T'QQ1_Q1rQ5TQ!#Hg$RQ!#Hb~!#HbWPO!#Hb3!$tQ$5~!#Hb@Q4fO3Q!#HX'!sn$@!s0+?!s0'!#HX'!s|%60O4Q4hO4S61Q5E!#Tj$2!#=o%Q!#=c+Q!#=^%5TQ61Q5FO2S62O3!~B&>!#?b5GO4eS63!#?b,JQ5OQ!#=y+Q!#b>$4eQ4ef9!#=l%4eQ!#=f'5~!#=`E5^Q5_!#Xo-T!uN%4!#<>F4e!#:v/5`Q3[O1S65O2S66O2S67O2Q5dQ4eQ67Q!#;{$!#3R$4eO2S68Q1J!sC%O2S69!{k%!s<+!t&/1LQ17O1S6:O2S6;O2S6<O2S6=O2Q5jQ68Q69!s+$=Q5k!s/$8!#;x%68O2O3Q!#;s<5m!vc%!#6|%4eO2Q67Q6<Q!#;5^!#:H'5rQ66Q6;!#:=_!#9d'5tQ65Q6:Q5uQ!#9OKwQ3[Q6:!uW&6:O2!#9?K6;!#9?-!s4$!#9?$6<!#9?=6;!#9??!sb0124Q4HQ!#`50V!zD%!}A$R!#5BB!#57$!#5+1!#4vE62Q2!}d&[!}d?IO!}aAJ!}a$?!}a-!#Nv'!v|B4QO2S6@!w#,4Q!w#+4R!w#1S6A!w&04Q!#jj36B!w,04RO2S6C!#jm/6Dg02==Q!#bd$!w6+U!w6%EO2S6!s_'G!wt'FO2Q6C!s{'O!sb3W!sb%HO2!s_&I!u/3Jp-0!zf&36Q3yg02=nS6Kg02>ZS6L!#=v$?CS6M!sJ$XO2S6Ng02?lS6O!sD%@U!sh$f!%%X$2S6PQ!sT&YO2S6QO3S6RO3g02A6S6SO2!t9%Q6KQ!t/$Q6RQ6NO3Q!sB%!#@E$O3O3!#@I&g02AbS6T!t=%B@S6UQ27O1f1Q!s;$Q!#m{$2O2S6Vf2Q!sE&O4S6WO4S6X!#Sm`!#m'$4O2S6YQ5]Q48!#@J&6Z!#@H'!t$9g02B^!#U0W!t61[Q6ZO7S6\!t>B!#Aw;!t<@8Q49Q6Y!t<&g02CBS6]!sX7f4O6S6^O7S6_!tY+6[O8O8!#BCBi2D4__x!}b%Di2E4__p!#mm$E!zC,!#PY$1!#bj$6`Q4NQ6`!s<&!#kD$O2S6a!#my+3O2f!wa$b!sL&3!sb&c!{O/!#C6-!s+$D!s+$Ef0Q1JQ6H!#n{$6dQ6HQ6If8f@p+01SO6S6e!#58Li2F!#CO%3!s7$F!#4b&!#W{$M!#W{+!#\6%2O3S6f!#4d3NO4eg02CfS6g!#4f$O2S6hO6!s$%g02DGS6i!sZ/!#^3%CQ5QO3O4S6jeQ6jg02ENS6k!sk$!t2'QQ61O3S6l!s['N!s/'!#^P&!#_'+C!#]|+O3O3S6mO3S6nf0O4Q!tO+QQ61Q6nO4S6oeQ6og02F\S6p!#hm%!#hj$SQ2GO2S6q!%,~9!sJ&HO2S6rQ2MO3S6s!sG6!wn$tQ2TO3S6u!sG6VO2S6vQ2WO3S6w!sG6YO2S6xQ2[O3S6y!sG6]O2S6zQ2^O3S6{!sG6`O2S6|Q2cO3S6}!sG6eO2S6~Q2iO3S70!sG6lO2S71Q2mO3S72!sG532O2S7!#lf,!$vB%S74Q3qO2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2fzQ6pQ6sQ7<fv!s1$uQ7;fr!s1$wQ7:fn!s1$yQ79fj!s1${Q78ff!s1$}Q77fbQ6pQ70Q76f^!s1$2Q75f]!s1$4Q3qp+01KQ1\O4!s$5!uO,!xf$!#Ke+S!#Ke~!#KeXQ!#Ke4!${C$!#Kb?S7=!#Ke1!sn$@!s0+?!s0'!#Ke'!x9%4S7>!#Ke$7?Q5EO2!{w16r!vN&7?Q4oQ59O1S7@!sL4t!sL+g02G7S7AQ5EQ4mQ2SO1O2S7B!sY4v!t#1?O1S7C!sL4x!sL-mQ2ZO1S7D!sL4z!sL01MO1S7!uA5|!sL-n!sD4~!sD,7AQ7C!t>$h!u4%F!sT371!t@1!%B4'7G!sQ43!sQ,5!u}'3q!$2[4O2S7HeQ7Heg02H?S7IQ7?!}=&6g02IGS7J!#?a$IgS7KO2S7Lg02JoS7MQ27Q7KQ2FQ5EO4Q36Q7LQ!s=+1MQ7@!s=52NQ7B!s=6UQ7C!s=6XQ7D!s=6\Q7!tA62_Q4n!s=6dQ7F!s=6kQ7G!u-6[Q5!to$8Q7L!{a9S7NO3S7OeS7PQ7OQ6p!wA$qQ1Jp!%LX0!s%~!s%O!%$1$!s$>S7Q!sIC!s$AS7RO1S7SO2S7TO2S7U!v1$!#S^&2LO2S7VQ1JQ2LQ!sM%WO2S7X!sM0!%^L,7YQ1J!#5a+!sY%ZO2S7[!sY'{!sH$z!sH0\O2S7]!sH'}!sH$|!sH0^O2S7_!sH&!#j,1!sH%`O2S7a!sH'5!sH$!#6U'!sI%bO2S7c!u21!$UN'2S7d!tG$!#6z'!%NF%S!vH%eO2S7fO2S7g!sh1~!sh-h!sh$~!sh2!#XU$7iO2S7jO2S7k!sh1Pp+01R!sh%lQ!$+H'RO1Q!s[%mO2S7n!s[1!#8A&R!t'%oO2S7pQ1JQ7oQ1LQ7QO1S7qO2S7rO2S7s!#<t%tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2!|0$qQ7T!#Q/:!#G'%!#f5n!#I;93O6S7}O7S7~!#eP+=!#I7B!#Hy$S80!tw&1DQ4If1O2S81Q4K!#H13ES82f0!#e%$!~q8!%Qc&!%X358!%bI&S84p,1Sp+01OO3!#HY@!vw~!vw07}!#Mf@!#j%183O2!#i~$!#ik'O7S85!#};L!#}{&!}-$86!#O|&87!wyK8!wy+f1!#iZ'!w&+O2S89!#iT$!t0%:!x:7;f0Q1q!wSLO4Q6pQ7XQ7|!s/$VQ7W!{`~!{`1!vo@!#Pv$iO2Q49!#{/,7}!$%nK8Q49g02KO!wg&5yO3S8<!$%sI!w['=!|V,1EQ1if0O2f1!$<w$1FQ2If1!#pU$8>!#n/0!wX'?f0Q1p!$O%$+01P!|-~!|-p!$,N$!{s-!w=I8<Q4>Q!{e+!w,K@!{b1f0!{Z&Q1JQ8>!{X$!v{7Af0Q1j!v{M!{V&[Q7{!s/$YQ7Z!{V~!{VN8Q4>!{N<!#8DKB!zl-J!$I1%!zl$!#8H8Cf0Q1y!#@J'p+01N!z^^!#c+1!#aq'g02L2!s-&[!tm$MO2Q6QO3!#b9&!#bg$WQ3XO1O2Q6NO3S8D!#bK3S8E!wN+!#b2$!#bB26W!#b8-O4!#4J|2=O2S8FQ49!#bZ&1Q17O1O2S8G!x5'6^!x5-!tQQ!#>T95O6S8H!#:yHg02MDS8I!s4$@Q8GO3!#;%3!tl+87!#aTD!#aL$!z'%i2G4__p!#a`$GS8J!xo0!#6,$2=f1O2f!${D$f!%sT%f!%{v%f2!~?%!~F'f2!~E-S8K!#aD:!s+$GS8Lf0Q1uQ2@!#F=-!{0-I!{5%6!~pH]Q7zQ6pQ1{Q7\!$=t~!$=t2@!#:~0!~QMS8!|C$1EQ1Mf0!~A4S8Nf0!#K:'p,3PV2!#rfBS8O!uq<8JQ!w8%{!w82z!w82M!w8J_Q7y!w8$}Q7^!tE=MQ!u?%|!u?+HD!u?FP!#4UG!#3U4!#3[/2Q6WO4f1!#3W+!#@y}!#Xs%2S8Q!#3Z,ZO2S8R!#3Ue!#3:JQ!#35+R!#35n!#3,&S!#3,5!ur&!#32'!~ZETf0Q1}Q2B!#Q/-|!zH,!$Wl%!zHIaQ7xQ6pQ22Q7`!zH=0Q!#M@+!$=M,!$3J'8U!$3$/K!#Co~!#CoQ5{O7S8V!x'0!#?7HW!#Bv-5}O2S8XQ!#KA8Yf0Q22!uzQ!wH&cQ7w!wH$5Q7b!wHD2;!#X4+p+01J!#@Ag!#@G6!#@#&[O2!s71!}M$Z!s:'QQ8!$nV%!#@>1!#3d?4!s64!#{g$3O2O4!#3}$!s\9VO4!sc<4!sc%!#4XE!~kF:!v3$JO2S8[!#4?&lO2S8\!$>0%!sG%jO2S8]!#:`2!#{As8\!#5]'!#AQ86O6!tNF!t7F[!uBa!tm:7O6!#7%J]O3Q4>!#6v=!#6zJi2H4__x!$9{$Hi2I4__x4!s4$I!#7>0^!{s6!#C5$2f3!#RQ&!#}e&4O2S8_f5O2Q8_Q1Df8Q1JQ1rf3f4!#CY/4!#Nx0!#~$BH!s+$I!#8:0`f0Q25Q2EQ2DQ2CQ2:!~]1Ep+01Fp+01G!~l%:!#3zGgQ7v!s/$dQ7f!#Oj~!#OjK!#Jk%!#Ojba!#WX/2=!#OjAbf0!#CX/p+01I!#WK~!#WKt!#NO%?O2!#WSQ!#`E/e!se,!w0Jc!#W[3!tR$2!#`4%e!#WZ8df0Q2>!w7R!zs&kQ7u!s/$hQ7j!zs~!zsNQ!zshe!zs0!#D?&!zxAff0!#D0/p+01H!zx~!zx|1V!zxai!zxTg!zx4!&[p$!zx&i!zx9hf0Q2A!w7R!zx&nQ7t!s/$lQ7m!#H3GPp!$@j$!ti$!s5,p+01R!xT[Q8gQ!u=$!#t4-WO1!t/T!uL&sQ3q!s/$pQ7r!uLD6dQ6Hp+01S!zd~!zdTA!z2Xq!z2Ti!z2/!%+p$!z'$q!z'9j!wl+6HO2!vWKO4!$4S9!$4U%!#@P%g02MgS8k!$4W%T!$4W~!$4WXR!s6+7oQ!$Y/N!s_$@!s0+?!s0'!$4H'!#wn$!$Y+%8lQ58O2S8m!#k2%mQ7SO!%\]&!#|g&8kQ8lQ59O2S8!%:^%8n!sO>:O2S8o!sO&o!sO>;O2S8p!sO&p!sO><O2S8q!sO&q!sO>=O2S8r!sO&r!sO>>O2S8s!sO&s!sO>?O2S8t!sO&t!#>f$!sO8@O2S8u!sO&u!#7=$!sO8AO2S8v!sO&v!sO>HO2S8w!sO&w!}'%2!$559O2S8xeQ8xeg02NkS8yQ8lQ36Q7J!$WO$O2S8zQ7M!$W]%58Q7SO4S8{Q36Q!s@09!s@&|!s@4:!s@&}!s@4;!s@&~!s@4<!s@%90!s@4=!s@&1!s@4>!s@&2!s@4?Q7eO4S93!s@4@Q7iO4S94!s@4A!s@&5!s@4HQ7qO4S96Q38Q8zO1S97!|t9S98O2S99eS9:Q99Q6pQ!#@=+F!}5,T!}5+T!}5+T!}5/!$/?$9;Q3Xf0O6S9<!xN%9<Q1LQ1QO1S9=O!$hL$122S9>Q1D!t:Q9;!#pZ&!t0%?!t0&?!#=|%!t$'@!t$XY!s{%A!s{&A!s{2B!s{XZ!s{%C!s{&CQ!uz1D!$1@$9EO2S9FO!#sS%P4S9G!t',f0!$[j%2!tN/g02QLS9H!sN1S9I!t9&I!t90eQ9>eQ6pQ9@Q9F!t5%R^S9J!u0,!t5<T6S9K!sN1S9L!t5&L!vE0eQ9@!t5%BQ9EQ27Q9J!v0,!t09Q9K!sI1S9M!t'&M!t'3B!t'%DQ3q!t'$GQ9;!s|;H!sB&S9!%I~%9N!v13De!#<D,!xN2g02UHS9O!#<9%V!#<9~!#<9XT!s6+64!#<9O!zo=!#<,&9P!}}%3S9!$ao%9Q!v[0!{s39OQ9P!}T-3S9R!s_&R!x30!s_:Y!sZ%S!sZ&S!sZGZ!sZ%T!sZ&T!to1!#9D+S9UeQ9Ueg02VMS9V!x@&U!x@~!x@ZS!s6,!$=i&!$?X$9W!xOPS!xO+S!xO+S!#7S-S!#Ab-9XQ!#9613XQ9=O!#9g3!xM&Q1V!sB6Y!s=9Z!sp%!#9u+S9YO2S9ZeS9[Q9ZQ6pg02WVS9!$t/&UQ9PQ7Mg02X^S9]Q2vg02YdS9^Q!%;<$2FO3S9_Q3;O4S9`O4S9aQ1DQ!sh3Q!sc$Q9^!%;R%1LQ1bO1S9bO3S9c!sf&dO4S9e!yE$Q!%6:/!$|B,!s9%F!$hW&9f!#3x%3Q!$AM$9f!#M:C!$>H+Q!#OK[6@Q6AQ6BQ6D!#MG[!$=PJ!%%H2FO2O3S9gQ49Q!%$'+!#M9G!tz&89!vk%f!%\u%9h!$nI0!#M:'!$=A/!#M0C!s+$!$q['!%#[1!#39'!%#D$9PQ5EO2S9i!%Lg&!t`$Q9i!xL,O2eg02ZjS9jQ9PQ9_O2eQ2vp-0g02[oS9k!yn'`O3g02\LS9l!z7-g02]PS9m!sL-S9nO4Q!sv&nO2!%Lk,101eQ9a!#:u$e!#S|%!u%%3jO!'$X2Q9b!tt&!#SOs!$Gs-!#maD9g!xpX1!#7g&h!xf:!#yb1M!|9~!|9FV!|9X9b!$GX'!|6YX!|6+!x]+!vK8!#z31O!|8R!|&6!}M$o!~K%!|&+o!tU,O2e!{,'c!{}+Q!{x,dO3Q!{s0Q!{n,dO3S9p!{n,p!{n6e!#Bn&g02]mS9q!sq/!#OY$!st$O2S9rQ9`Q36Q9rQ9dQ38Q9rO1S9s!#9Z$tO4S9ueS9vQ9ug02_6S9wp,2fxQ1`g02`BS9xQ4sQ36Q2vQ3;!s/-8Q2v!#<W$S9yQ36Q1>Q7KO1g02aMS9zQ5F!#=>$!s>&Q9zQ5IO1Q38!s9'!se'{Q7NQ98Q9tp+01WQ!#?R~!#?RQU!s6+6E!#?C@S9|Q4f!#?D+!s`$@!s0+?!s0'!#?D'!$]C$4S9}Q4hQ2s!%[`%VQ2ug02bRS9~Q4mQ2~O1S:0Q36Q7KQ4o!#?C$!s4,!$A,%1S:!s<'7@!sE-ZO1S:2!s7-[O1S:3!s7-\O1S:4!s7-]O1S:5!s7-^O1S:6!s7&5E!s@,4pO1S:7!s@'B!s/'L!sI-s!t|/4t!s40u!s40v!s40w!s40x!s40y!s40z!s4+7!tP'7C!s/'D!s/'!u,+n!s8'F!s/'G!ss,53!t%/54!s405!s406!s407O!{@$!{=$3!s$IS:8!sA=9Q38g02c[S::O1Q3WQ5HO1S:!}9$8zQ!#ZW'!#ZF'!#Z5'!#Y|'!#Yk'!#YZ'!#YI'!#Y8'!#Y#'!#Xn'96Q!#Fg4!$Zv$7!$^y$:<!#Ft<!sB8Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=84p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!y>952!s=93!s=94!s=95!s=96!s=97!s=%!#a/:!s$cS:=Q36Q9]Q9_!s/'cQ38Q9]!#;D%:>Q38!#=J%9]O2O1S:?!sH'Q36Q7J!s%'K!#fF$:@Q5vO2S:AQ7KO2S:BQ7MQ!s4$!s/$@Q5vQ7M!sV%!#O<$O4!%;k%I!uy%!sYBEQ1!sY$_O4Q5!s0$8Q:BO1S:C!u&%DO9S:EQ6nQ4DQ7Jg02daS:FQ3z!%+x$2S:G!t#$!s9+Q!sU$O4S:HO2Q1WQ:Gg02ejS:IQ1`Q!#?M$4EQ9yQ9{g02fkS:JQ2s!#>Y$g02h7S:!tl$9|O2Q9tO5S:LQ!%-9&8Q:HO3dQ4Fg02hWS:MQ16f0O1Q16f1O!%p8'6f2O1f1f0!%`6,i5S:Nf3f2O2Q!s/$!%1'$:O!#D~$!sN%Q:N!'6F$!s/%0O2!sh%16f3O1!sA$!%pc%S:PQ:O!sB&4O1!t$$!sB&g02i_f2!tO%f0n20!#Cc&12!s-%0i2J2b!#S?$Ji2K2b!%5V$K!s+$AS:QQ!uR4:PpB112J!s+$K!s+$AS:Rf0Q1;Q2tQ1_Q2sO1S:S!%X=&s!wJ%!uM$!sK%!uO$Q1;Q:SO2O3dO4i2L1HpB212LS:Tf4f3!u/&L!%u9-g02jCS:U!#[u%X!#[u~!#[uXV!s6+6>!#[fO!s_$@!s0+?!s0'!#CH'V!#[f-:Vg02kHS:WQ:EO1S:Xf!&4`&!'=v%Q!'=q$2lLS:Yg02mTQ7Ng02n\O2S:ZQ:XO2O2Q3;O3S:[!%$q%!%w_'Zf!|e$\O3S:]!#LX,0!wK%o_S:^!#J#%WQ:VQ:EO4!%yv4X!#E<%W!%yv$:_!%yv,!%&%$:Vg030cS:`!u>&aO2O1g031eS:bQ:V!se$g032lS:c!sJ&dO3!%z7%!#b'$!zk$!&#E2!y;+Y!y;~!y;ZW!y;,H!y;PW!y;+W!y;+W!y;/W!y;0eQ!y-0!xU5[!#4+&f!xR2Q!xM+XQ:e!xM:Y!xM&X!xM&g!xM5eQ!x@%Q:bQ:e!sv&!x-9!&$Y@Z!t:&Y!t:&h!t:-30!s@,O!&$;?X!#Om$!&$;8\!&$;9:i!yy,S:jf0!yx3[!yx~!yxZY!s6,!#i+&!'',$!z+OY!z++Y!z++Y!z+/Y!z+0k!z+C]!#3[$lO3S:m!z/<ZQ:k!z/:[!xs&!'+}$S:n!z/5k!z//k!sv&!z/3!x+0\!x+~!x+ZZ!x+5Z!x+TZ!x++Z!x++Z!x+/Z!x+0oQ:Xf1!x+51X!#@2$S:p!x5&^!s5%qO3S:r!x5<[Q:o!x5:\!x5&[!x5&s!x5+!%<;&:o!x5/o!sv&!x51!#36@^!t2&]!t2&t!#363]!#36E\!#36>`!u~%u!#396v!#39-wf0!z,,^!z,~!z,Z\!z,5\!z,T\!z,+\!z,+\!z,/\!z,0xQ:Xf3!z,86!vv%y!w,&!'3L%S:z!z&<^!vz&_!vz~!vzZ]!vz5]!vzT]!vz+]!vz+]!vz/]!vz0{!}-:_!{z&!'7y$S:|!{z+4!}-'{!}-/{!sS%!}-3!wx5!&L}$:}!wx&b!wx'~!wx<_!wx&`!wx~!wxZ^!wx5^!wxT^!wx+^!wx+^!wx/^!wx/;0!wx:`!wx&_!wx%;1!wx+5!wx&;0!wx-;0!sS%!wx0!#5~@b!t0&a!t0&2!#5~3a!#5~E`!#5~>d!y4$;3!#5~5;4!#5~,;5f0!yp39!sb%6Q;3O3S;7!yg<b!yg&c!yg~!ygZa!yg5a!ygTa!yg+a!yg+a!yg/a!yg08!yg:c!x]&!'?u$S;9!x]+8!yg'8!yg/8!sS%!yg1!w>/c!w>&d!w>~!w>Zb!w>5b!w>Tb!w>+b!w>+b!w>/b!w>0:!w>:d!w>&c!w>&;!w>+9!w>':!w>/:!sS%!w>-!}}Af!t-&e!t-&<!}}4e!}}Fd!}}?h!#M59;=!}z,f0!y0,e!y0&f!y0~!y0Zd!y05d!y0Td!y0+d!y0+d!y0/d!y00>!y0:g!x$&f!x$&?!x$+<!y0&!ve%g!ve~!veZe!ve5e!veTe!ve+e!ve+e!ve/e!ve0@!|4/!s]$f!|41!v~3h!v~&!'HN$S;A!v~+=Q1_!#{7$;B!sH,O3S;C!&%P+!su$!s[3!w[+h!w[~!w[Zf!w[5f!w[Tf!w[+f!w[+f!w[/f!w[0DQ:0!w[+D!vj%38Q::O1O3S;E!wc<i!wc&h!wc&F!w-+>Q!w[%!s@%!#3}&ef0O1Q;CQ:QQ!#hA&30Q;B!#h9&~!#h9130!#h9';B!#h9%!#h4%;G!#?M&YQ1;Q2~Q1\Q1]!s2%!+D+$;HQ;BO3S;IQ5VQ1<Q;BQ1<!u=5k!u=&j!u=&J!u=+@f0!s?,O3i2M1b!yq$MS;Kf1Q30f0O6!sx5j!sx&i!sx&L!sx+?!#7v%!s@%O3g033oS;M!#8k=l!ss&!'J9$S;N!#8k3k!#8kE!++u$;O!#8n:!'J\9S;P!#8n&f@Q6p!|a'!vB-!tS&j!tS-!+%-3@O4S;Q!th,1Xf@!%tC$;R!tr,i!#:_$S;S!tr01XfB!#Dw$T!t{&m!t{5S;UO2S;VO2S;Wf0Q6pQ;QQ;Vg034IS;X!t_1!vT$f@Q3:p+01ff8Q4FO9!s[$SQ;U!yF&!t;%k!tw$!s6$WQ1<f0Q;OO!%$v$Mp+01cQ;Rf8Q32!{+$vQ35Q32Q3:!#]C$O6!uB%f:f1g035ZS;Yf1Q3:Q3:Q4Ff0O5O2i2N2Hr!sy$N!s+$0O4O4S;ZO4O4i2O3Hms!{^$O!{d%i2P4__rc!s4$P!sX$Oi2Q4Hinv!s4$Q!&KQ$n211100001012!#sC%!sF$Li2R3Hf!tA%R!sSES2H!+'q$S!sRC!yB&!sL&0!sL-122000i2T1!&%9$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!uy%Xi2Y4Hsc!&pP$Yi2Z3Hs!v$%Z!#BD5!&il/3!&iN0!&hV-e!sbC!&jP&Q4EO!&jQD!t%0i2[2A!v>%!&8|$3JQ4_O1!&8U,!&b4%!&%a,!&aE,4EQ5KQ!&`~/;[!#zm'3S;\O3S;]O3S;^Q!&\s1;]Q!&DI1;\Q!&9x-!sp,!$CAFQ6GQ!&7K3!%9|+8ZQ6OQ27Q6PQ6NO3!%9^%S;_!sP&;_Q!%9j'!%9l-!&5iBg036eS;`!$C{76ZO6!%5XB!&4YD!&3H,!t6;[O6!%5$L!s+$!&3Q,6`g037IS;a!#4f$Q6aQ6bQ6cQ!s8'!s+8!$E6&!%E-%Q!&2_N!s+$FQ3JQ6fO1!&262;[O4eQ!&1~+Q!&1y9;^O3O4S;beQ;bQ!&1t$!&1d';[Q6mO3S;c!&1;5;cO4S;deQ;dQ!%w}$!$iI$!$Vf$9vQ9uQ!$D3+Q!$D-74!$AB$v!{P%eO3S;fQ!$CM3!$AG$!$@m5Q!$@h%|O1S;gQ:9!#@i&Q:;Q:=Q:>Q!$/i,:DO9S;hQ;cQ4DQ!$,n3!s@$O4S;i!$,n&Q!$,i1!tj%!$,C/;i!$,C$Q!$%O<Q:UQ:VQ:WQ;hO1S;j!#~M7Q:YQ:ZQ;j!#~9+;kQ!#}w3Q!#}r0;h!#K~'!#}X7Q:`!tD&l!#aq'!#}N$Q:c!s@&m!#}II:eQ!u20;kQ!#z:B!tm/!#yx7!te-!#yx%!t]:!#7g5!#y^/2}p!#y^-!#xf-!#xc-:k!u:5!#uEA!u:/!#u'7!u:-!#u'%!u:4!tL'oQ;j!#r#,;kQ!#q\B!tL/!#qB7!tL-!#qB%!tL2!vX7t!vX4!#q$'!#p,-!#p&$:xQ;j!#l~,;kQ!#l^?:{!u+0!#i@7!u+-!#i@%!u+3!t:,!#hx>;0!t:/!#eZ8!t:,!#eZ&!t:0!v>6!#e@/!v>%!#e@'!#dE-!#dB$;kQ!#d'?;8!tr0!#`e7!tr-!#`e%!tr1!#`e0;:!sx0!#]G7!sx-!#]G%!sx-!uj7<!uj4!#],'!#\5<;>!tX0!#Xo4;@!tX/!#Uk%!tX0!s`%!#UQ2|O1S;np!#UQ/o!#UQD;DQ;g!t=$!#R82!#Qv0!t$$!#Qv7o!#Qv-2}Q;n!#Qv&|!$;12}!#Qv+n!#Qv/!#Qs0|!#Qs,|!#Qs%pQ;nO3!#Qp&nQ;Kf1Q2}!#Q#,!#Pe/!wV%!#Pe&Q!#P`4!#PF/!sT%!#PF'!#OKE!sX%!#OK';Wf0Q!#Kf$!uG$!#K_%!s+$!#KW%!s+$Q!#JNGR!sLH!#KBc!tl$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#JgC!v+%!#Jga3;!#JgR!s/$[f0O1n10212M12001021112T1112A!u5$M!s+$0!tW7!';\6Q4EQ!';;G!':C-ei2\2Ll!s5$\!$DO$!'=F,JO1O2!#K&&!#EK&L!#_]%M!#_]~!#_]XK!s6+4M!#_QOK!#_Q'K!#_Q'K!#_Q-K!#_Q/qO3S;r!#O:%4lQ4nQ5BO4S;s!#NCC2!%r0s5R!%r09!s[@S!%~=/!#LyB!w%$EQ4Sf0!$~S$2bf1O!$j\/f!'0h&PO1f5O!'0hCJQ5TQ;qQ4n!&Wf$;q!&Gv$!&eD-LQ;qQ;sO4eQ!&WY$;rO2!#LP-!sG$!#L0%s!#SQ-tO4S;ueQ;uQ!&WN1M!z}&N!z}~!z}ZL!z},V!z}PL!z}+L!z}+L!z}/L!z}0vO3Q;t!#OO0MQ;vQ!vU%weQ;wQ!&Y_1O!&Y_$;x!&Y_=O!&Y_$;y!&Y_$;z!sG6OO2S;{!&Y_$;|!sG6VO2S;}!&Y_$;~!sG6YO2S<0!&Y_$<1!sG6]O2S<!+D-$S<!ts7`O2S<4!&Y_$<5!sG6eO2S<6!&Y_$<7!sG6lO2S<8!&Y_$<9!sG532O2S<:!#dB+!+W&%S<;!%9O$<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2S<CO2!&YT$;zQ<C!&YT$;|Q<B!&YT$;~Q<A!&YT$<1Q<@!&YT$<3Q<?!&YT$<5Q<>!&YT$<7Q<=fZ!s1$9Q<<fY!s1$;!&Y_%G!&Y_C;x!#q%/O!|K~!|KZM!|K,[!|KPM!|K+M!|K+M!|K/M!|K/<D!&YM5;y!v<&<DQ!&YE4;{!sD-!&Y03;}!sD-!&Y$3<0!sD-!&Xx3<2!sD-!td4<4!sD,!&Xp4<6!sb-!&X`3<8!sD-!&XS3!{@%!sD%!&XSB<EeQ<EeQ7IQ<D!yR%7NO3S<FeQ<FQ6pQ!&R/$!&Qf$!&Q9$!&Pu$!&PY$!&P=$!&Ox$!&O<$!&NX7NO1O2S<GQ!&NX'N!&NX&<HO2S<I!s[04^O2S<JQ1JQ4^Q7!}I$KO2S<L!}V&MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<TO2S<U!&NAE!%3r5!%}C[Q88Q!&G[1!%{;JXQ<U!s/$!&G[>Q8=Q!&D12L!t{]@Q!&A%2L!t|J[Q<T!s/$!&A%>Q8BQ!&>S6!%}8[!&3=+!&7O=E!t1%!&'sH]Q<SQ!&7O'!&4_a!tH$I!&4_K<RQ!&4_'!&3h<Q8SQ!&-_C!}q$H!&-_K<QQ!&-_K!%3b1G!x&]WQ!&+C6G!z0JcQ<PQ!&+C[F!u,]^Q!%yjCAp+01Bp+01C!t;%:!uIHgQ<O!s/$!%yj>Q8aQ!%w<7E!uI]cQ!%s}7E!wQJkQ<N!s/$!%s}>Q8eQ!%qJ7D!u-]!%kt%!%n32D!u-I<IQ<M!s/$GQ<H!yYD1!%n3&S!%n30S!tC%N!u=d!#;g-S!%n3,!t/K!uL&L!%A5%<JQ<K!uLEJQ9WQ1OO2Q9Wp!&_H^Q8iQ!%k],9W!syM!%k]IQ!%kX'P!#FP~!#FPXN!#FP+^!#FPON!#FP'N!#FP'N!#FP-N!#FP/V!%kX$<W!#U1$<W!%hj9<V!%kX$<X!sO&X!sO>:O2S<Y!sO&Y!sO>;O2S<Z!sO&Z!sO><O2S<[!sO&[!sO>=O2S<\!sO&\!sO>>O2S<]!sO&]!sO>?O2S<^!sO&^!%kX9<V!%kX$<_!sO&_!%k/9<V!%kX$<`!sO&`!sO>HO2S<a!sO&a!%kXC<beQ<beQ8yQ<VQ9!xF$ceQ<cQ!%gf:!'K~:60!%gW&<d!tM&d!%dS0<!']i$!s{S!%gO,<f!t$&f!%fR0<g!t$X!%gO$<h!s{&h!s{2i!s{X!%gO$<j!s{&j!uz2k!#JN%lO2S<mO2Q!%d+$!s~+!%d3<!sI0S<!%u=%<n!%d:1<eeQ6pQ<gQ<mQ!%f6%@!t'BK!sI1S<!%uq%<o!%f61<g!t'%iQ<lQ!%g;-P!%g;D!t'+!%vM%<p!t'3i!t'%k!%g;+60!v-=!sB%S<!%vs%<q!v#3k!%g;=Q9OQ61!%dJ&<!%w6%<r!%dJB61!%dJ/<!%wF%<s!%cnB61!%dJ&<!%wQ%<t!sZG!%dJ$<!%w\%<u!%dJ;<veQ<veQ9VQ4iQ9YO2S<weQ<wQ1\Q!%N?'QQ61Q9sO4S<xeQ<x!$0V4;e!$05,sp+01SQ7=Q4fQ7>!$05/R!$05%!%Io9!%Ib4!%IZ'!%IR'!%IJ'!%IB'!%I:4!%I244oQ4rO1Q!%Er<!$1c1!$1]'!$1h,CO9S<yQ;t!$1h7!s@$O4S<zO!$1h:!vE$!%8N,Q!%8I$7=O2Q9sO5!$2%,<z!$2%G8lQ:WQ<yO1S<{!$2%><{O!$2%'<|!#YZ%!$Ha'V!$Fd4Q!#~d-SQ8lQ<y!$W=6T!xI&SQ2!+QD0!#Z\$8lQ:`!to&}!#}Q&8l!sX%:c!s@&~!$2TI9XQ!u]0!u@5W!u@BT!sj$!u@8U!u@&T!u@99XQ!u8,9!t;$TQ!u0:!$_j@V!t7&U!t73!$Dc$U!#vC&!$Mz=T!$_g>Xf!+S}D!vq+!#Eq$W!#Eq%9|!#Cn$9}!#C?$=0!w7CY!w7BVQ=0!w7:W!$<',!w76=0!w7-=!v9$V!w75!u=&:VQ<{!$4|,!tw+:pQ:\!tn>W!sa$y!$:X6!$5/'V!tW-!$:P&!tW2Q:j!$}S-Z!#Ia~!#IaXX!s6,!$[6&X!$[6SX!#@T'X!#@T'X!#Im-X!#Im,Q<{!$7P,!wX,yQ:l!wX>ZQ:k!wX0!$;/+!$7['k!wX/!$;/%!wX3!tE3}Q:q!tE>[Q:o!tE0!$;$+!$7f&:o!tE/!$;$%!tE0Q:w!$7-$!tE+;6Q!%+$2Q!$:A3!tE/!$:A+!#j>&:{!tE/!$:A%!tE1!$:#3!sx-!$:#,!$79'!|i/!$:#&!sx-Q;5!$6Y-a!{<&b!{<~!{<Z`!{<5`!{<T`!{<+`!{<+`!{</`!{<0y!$<-6!$9Z'8!vy/!$<-%!vy/!s`&!$;n+=!$cH%!$rQ$O3S=1!$9R2!sS/!t5&:!$dy-!$<C%!$dy'!t:1!#6q,e!#6q%d!#6q0!$ds&!s=%O!$9{/=1Q;GQ!$c`7!$<Q,!$cF%f!sg+012M!$c>2!$=m,?!$st2!$9=5A!#;a3g!#;aEfO1O1S=2!#;d:!,5;A!$:5/!uV-!tP&f!tP-!$bE-!$b;-!$nG$3S=!tP1!$b2'i!$b25=4O2S=5O2!$b/'=5Q!$b&6gf@Q39!ym$!$b&,=3Q=4!$b&/g!$b&3=2O!$b&,_!$b&89!#J;%!$b&,Q!$a}$9!$a}-!sn$!$aw,O!$=4~!$=4~!$=4UU!zU4!$:U8!$;[K3;!$;[W]2Lg!s5$]f0O1n200212M!ua%2!uj$!s'$i2^2b!ui%^!s+$M!#Et@J!#3%%I!#3%0!+se6HO!+se8HO1O!+seDI!~'FH!#Ff>L!#FfBei2_3Hsw!um$_i2`2Z!+X>$`i2a2C!v3%a!s+%i2b2_H!s`$bi2c2H!+k}$c!z&?!$j?$d3KI!{W%di2e3Kh!+@U$ei2f3Kw!s3%f!zK+0!zq9i2g3Kw!$jD$g!sSEh3Ki!+95$h!sSEi3Kh!$Au$i!sSEj3Kp!sS%j!sSEk3Kw!sS%k!||7!sS'!vF%l3P26!sS$li2m3P25!s3$m!w$+!t5<n3P2!&qW$n!~YCi2o3P2!#5>$o!tb?!sS%p3P2!yE%p!sSEq3P2!%c=$q!sSEr3P2!s3%r!u&Es2P!tT%s!t#Et2P!$fu$t!sR=i2u3HL'!w@$u!~M=!,}_%;Q2s!$O},sO2dO3Q1<efD!~bAfC!~_6fC!~\1;pQ1<eQ;HQ1<e!&'|0!t-&!~a5!,yc$^O!-##$!t6$!~e'!#X$,!,y@-37!u8'5Q37!u8%39O3!#XB%!#3A-fG!#3>Ev4Lil!zy%vi2w4Lai!s4%wi2x4Ln!s4&xi2y3Lh!$s6$yi2z3Lw!s3%zi2{3LIN!s3${i2|5Lstrm!s5$|i2}3LHD!s3$}i2~3LP!#9y$~i302LWpB2130i312LS!s2$1i323Lsp!s3$2i333H1!y$$33i345Hlook!s5$4i353Hai!s3$5i362HL!s2$6i372HK!s2$7i383HRI!s3$8i391s!s1$9!uw$@i3:4reg!s:%:o").
Qed.

End Walk.
End FXG.
