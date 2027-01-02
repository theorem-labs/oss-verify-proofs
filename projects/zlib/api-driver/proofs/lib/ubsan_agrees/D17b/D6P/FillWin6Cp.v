(*                   (zlib 1.4): the P twin of flush's 1.4               (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6Cp () := KReplay.lz_vm "#$nKC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6P:FillWin6Ap2RI!sqk4CSTL!ssk5LREGSC<!stgCp3FXG4Walk6I!s~y5ILINV!yL25Logic2eq!wuY!yD@9ds_insert!|i>Z01C9!tGU2E1!uZ'Mem5fp_sp!xF\2DP5DPImg5psegs!t|@2!v_83and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!uxe4fp_S!t2=add!t2Z8DSLayout8dsl_SIZE!t{iW!vK>t!tzdp_window!v0=mul!{Wxw_size!{9iPV!v#c6p_prev!t]iHD!t]fhead!w?t<ds_hash!wBj7fp_strm!uef!sm_Z!{4'z!}0l5fp_IN!t_c5zp_in!x4g6ZIface7arr_len!y/t8cs_input!t$t7ds!xK%!t#g!wg'!v1$wf_wsr!xZiwf!tnxhsr!s~t5wf_ni!wnt:cs_next!zoj!u%4a!u%u;cs_avail!u&w8wf_inlenC8!t$VPropExec4getrK!#KjC!#M#,!#Ac,4True!#C}\SymEx2Expr2z!#=w=sub!#CO?3!#G09x00I!v9V6CatSim6msteps00!v}amkst!#Km_6Segs6p7s6p_rom!#<`wlookahead!#Q@;4bool00!xXZ9!xX%Tac6reg_in!#M%s7il_clobK!u7A2!v]t=!#@?'hift!#AF|mask!#<Ct!#O>$_h!t$t!#Gg$!u'x;!#=F$star!w6h!#@H-get!v%y!#L2$!t%s7ds!#J4$!t#wheadC!#6X66eq_ind!|y,5Lists7ListDef6Forall02I!#33X6!#33$8sidecond!#3|[!so+c_denot!#4kc3mkEC!#3g:3app!#4+<list!#ag-!sF81!#6]dNoVals!#EId3fam!vNeF0'K!xsj1!#8$A1K!#gG?5Instr;branch_!sx&!#@Ec4expr!#AR92eq!#APge!|wD1!|-a9scs!|/j=!t`%_of_revK!#_F;1I!#D|<0!w]k!||=3nat!sEC!y4l3!vtd7pins_ok!#B{<prod00I!u$j0K!t7A1!#Hy;>pow_pos_nonneg!sN<:pow!sJ&I4!sJ&9micromega:ZM!s1';!s_%!uC$!#p6=!#6=$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKin!#H6=uni!t\?4ki!#5c$!t|D5!sJF4K!uHL!tA77EnvRing5PE!#5^%!stB3Op203!spE!#;o=!v>$!uvG3!sj<!#vT&2!wk<8B!sl&C!z\@CZ!sT$Checker_sound!sXA=!sX0C!zP<4find!vFE!viF7!w[I5!spE!yC7!}a;2!tDD5Psatz06!sOK5!sOK7!sOK2!uFN!z/7!#3C+3!sD@!|HF!uSL4!sr>3P!#A=$!x]G!#@#fvv!#:xc8vb_goalsI!#<z?!#zog;Lmatch!#^y%b_range!t#s2wb!tztp!tz{pb!xte3vf!#K|d8f!xu&!sperg!yg&!#G9_6region!#^-e;symex!#8i%!#a=^!$-+,3fwC!#E'dNoReads!#N^`9sym!$2a%1!w9bsentry!#FD[!t_5!#V5a3run!xme!uK$!t_%!#V8;6length!$6A=N00C!#ki?;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~Re7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#Uq_!v2+_log!zWA4BvWf!#bN78!#bN$_r!#Y^9x01!#6Yj9LREGS_via!tX<tra!y9c6s!#h8$!zoc:!#p[$_sub!#3c;4andb!#vZ<ltb!#oytMIN_LOOKAHEAD!th=neg!th>eqb!#lLm3arr!#jDwwrap!yB87f_equal!u;n4par!$+}e3z!#z1a!#?r-FRM!{s[MemRel6mapp!#7d[!sk&9!s7$_ou!uOl2LF!xE83!#5c\!$Aw0strm!t085proj1!t2c;!t2$calars!srh!#tq$A!src9dsl_prev!spihead!sp\!$:d&;z!vJe!sr'9zsl!$9_%!{8`4cell!#5t;7add_0_r!t|c<zsl!$3h+!zL<2!#3{dAszwrap32_u64_zero!|m9iff!ul<6modulo!t[[!#;~$Expr6!t[%!t7<8ltb_spec!#W>;8BoolSpec!$OR=8eq!slB7reflect00!#tlS5!#vWj5!tIT2!#p%j;!sok<!$6b_3rdn!#gSC1!$aw:?!s<26BvBase=bytes_le_to_Z!~ja<cell_read_at!|+=of_n!sF>9mod_small!#hF5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#HI8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sK69SatDivModCZ_mod!#uC%!s,&!#ez5!#n|29!#J;c7!#^I%!#3-`!#^H&!$#Ja7flat_ok!$/d<sn!#S:bsok!t0@fs!#N0d4RVal!x,F7!$$o75False00".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Cp ()) [] "#+b,p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LQ!ss&8O1O1O1pB1!ta%3ng005OS1?g005mp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf2f1O;g0078!sI$f2O2g008ES1@!sl-2dsf5O4g009Sf6f4f3O3g00:kf5f4!sX$<BS1AQ!tT$<\S1Bf6O1g00>7S1C!sR$>Ug00?]S1Dg00@eS1E!v/-1!s+1!s%2!sM/!vY&FO1S1GO1S1H!v/%!s$%S1I!s5/!s9%JQ!t:6!s/%IO1S1K!sW3LQ!tk9!sO4M!sO1!tY+S1N!wOB3HFWO<g00ACS1Og00A^S1PQ1N!sT$O2S1QQ1P!s3$g00B:S1R!t:'!ux&S!s6$!vH2!sB&TO1S1U!s2%VO1S1WO2S1XO2S1Y!wt$BWQ1DQ1JQ1LQ1MQ!t}JQ1OQ1PQ1Cp,1SO2S1ZQ1Pg00C^S1[p,1Sg00D;O2Q1XO!y^%ED!t6Zg00FKS1\Q1Cg00FgS1]p,1pO1O2S1^!tT$[Q!s:'g00H0S1_Q!tP$HMS1`!sv$!sT%a!t_&S1b!tb$Ih!ur`g00K0S1c!t],d!t]'!s:&Q!tA+!t>$L7!t>cM?S1e!t>,f!t>'!s:&Q!up'NFS1g!up+!tR/Od!tRcPnS1h!tR,i!tR'h!wI+R5!t@/S>!t@cTFS1j!sI$!tA%kQ1\!tA$!s;'g00UL!#3y$V_S1lg00X9S1m!ux'!s\$n!xl+o!tf$YRQ!y4+Q!vL+!s,$g00Zj!u+WS1pO4!u1'!~o/;!}9%qO1S1rO1S1sQ!zY0t!sX$!t],!sb/!s%+r!#3x-uO1S1vO1S1wO2S1x!uJ$\2!uJ<Q!ti23!sH/O2S1y!s@$g!tQ2!t0$zO1S1{O2S1|!t5$]J!t5C!x$&^aQ!wL-S1}!se$`=!ttICg00aT!sh1~O2!xl$~Q1RQ!#5Q%:O1S20O2S21O2S2!z5%c1!trF[Q1}Q!sz%nO2f?Q!#;23E!t]&A!#<m$dKS23fFg00eMS24Q15!tP$8O1S25g00f0S26O3S27!tS$fLS28p,1SO1O3!sn+Q23fFQ!sd&SQ!sW%9O2Q28g00gQS2:!tP$!xu4TO1S2;!xr+2<O2S2=O1S2>!t,;!sh+4O1S2?O1S2@O1S2A!tE&B!tE$Q!#7\$!sU-1!#;4,!s8/!sm$CO1S2DO1S2EO!#;O/O1S2FO2O1S2G!t`>1Q!tX%HO1S2I!tX&J!tX&!{}+1S2K!uM@2C!sL%L!sh&M!sh&E!#;H,2NO1S2O!sn=!u>%P!si&Q!si&SO1S2R!tL>!u1$!x&'T!tG0!vJ%!zS$U!v3'VO1S2W!v1@1G!sQ%X!s{&Y!w`'!v1,g00gnS2Z!t2&!t,,[!w:%\O3!xq<1Q1FO1S2]!sX%^!t4&_!u1,!vO&`O3O2!s$/g00hLS2aQ1>!s%$Og00hfS2bQ1Dg00ijS2cp,2fxfH!tA$<!y]1!yc/!y`/!s%$!{4,O1S2dO!yd2O1S2e!tx&ffGg00jlS2gO5Q!tA'0!tA42!tJ3!s}9h!s}&ifGQ2gO5!wb&!~^30O4S2j!w}00!yS-!{,$k!sq&lO2S2m!}|%l8S2nfF!t<$3Q16Q15O1S2oQ1Ag00mVS2pg00n6S2qf0g00o>S2rO2g010WS2sO3S2t!tA,2f1O2S2uQ23fJf1O2O3!#In$i201rpB1120!ws%i211RpB0121O2f0!si,HQ27!xZ$!#4=7IQ!#4/$>!s>5BO2Q!~+4IQ!}f%K!s>5!}<$O!s>5!|i$R!s>5!|K$W!s>5!{f$!{80IQ!zm%!z`4!sa0J!uA:J!uA:J!uA:J!uA:J!uA:J!uA:J!uA7J!uA9Q!|t-Q!|o$!{O+LQ2ffKQ!{c3i!s:&!tC%!zh0mQ28Q2nfJ!zC&2oQ!yj,!ya$N!ya/!y\/!yW7L!vv:M!vv:M!vv:M!vv:M!vv:M!vv:M!vv7M!vv:!s_/N!u#:N!u#:N!u#:N!u#:N!u#:N!u#7N!u#7!xu>PQ2ffO!xu6O!xuCN!xu<R!xuOP!v\:Q!v\:Q!v\:Q!v\:Q!v\:Q!v\7Q!v\8!s]/R!te:R!te:R!te:R!te:R!te7R!te5!xA>TQ2ffS!xA6S!xACR!xA<V!xAOT!vB:U!vB:U!vB:U!vB:U!vB7U!vB6!s[/V!tK:V!tK:V!tK:V!tK7V!tK3!we>XQ2ffW!we6W!weCV!we<Z!weOX!v$:Y!v$:Y!v$:Y!v$7Y!v$4!sY/Z!t1:Z!t1:Z!t17Z!t11!w1>\Q2ff[!w16[!w1CZ!w1<^!w1O\!uf:]!uf:]!uf7]!uf2!sW/^!so:^!so7^!so/!vU>`Q2ff_!vU6_!vUC^!vU<b!vUO`!uL:a!uL7a!uL0!sU/b!sU7b!sU,!uy>dQ2ffc!uy6c!uyCb!uy<f!uyOd!u27e!u2-!u_/f!#J`,CO1S2v!#J`%wO!#NL$Bfd!#JX&!s]1l!sG%2n!sG;!#OY'UO1!s{&x!sZ$fc!sU@G!sU+y!sU$g0117S2z!t6C2]!s_+{!u3&!#ev&1S2|!s_>;!s_+}!t@'2VS2~!t@,!tv79!s\'30!s\'44S31!s\'O!#>E+!yD=hQ2ffg!yD6g!yDCf!yD<j!yDD_!uH,hQ!xY-f!w$6i!xY/g!sG9!xF&f!sB7!x3%Q2z!sc;!ws$|!s>5!wR%Q2~!s_,!sD,!w:&Q31!sD'!w5-!so/j!u5/h!tP6j!u5+g!sB7!u5,!sc:!u58j!u5/h!u53j!u5/h!u51!yB>lQ2ffk!yB6k!yBCj!{j$32!yE8n!#3cNl!vm%!sq$!ug/m!vd+j!vC4m!vd/k!vd6m!vd:m!vd/k!vd3m!vd/k!vd2!sm/n!tj+k!tI4n!tj/l!tj6n!tj:n!tj/l!tj3n!tj/l!tj/!xN>pQ2ffo!xN6o!xNCnO!~j;r!xKOp!vG+m!u~4q!vG/o!vG6q!vG:q!vG/o!vG3q!vG/o!vG0!sk/r!tL/p!tL6r!tL:r!tL/p!tL3r!tL/p!tL,!wk>tQ2ffs!wk6s!wkCr!wk<v!wkOt!v%/r!v%6u!v%:u!v%/s!v%3u!v%/s!v%-!si/v!t%:v!t%/t!t%3v!t%/!sD&!w&@xQ2ffw!w&6w!w&Cv!w&<z!w&Ox!u^:y!u^/w!u^3y!u^/w!u^+!sg/z!sg/x!sg3z!sg/!sD'!vE=|Q2ff{!vE6{!vECz!vE<~!vEO|!uD/z!uD3}!uD/{!zg-!#vQ%Q2zf|O1!#vD$!s2%Q!t<%!u$'?Q2~!s=%:!#x]13O1O2S33!wf,?g015NS34!sW+`!sW6!#jz&PQ1Cf{!t8/1B!s_&g016iS36f|O1f{O2!sX-!sK&!s]&!s;'31!u=,!s2%Q21!u=+!u`%n!s^-PQ1[Q!t-%!s?-a!sD&?!tn,0O2S37Q1\f0!sF$O2S38!sE+g018FS39!uq%9YS3:f~O1f1O3S3;!t]&;!us$qO1S3<!x4%!#kq$21i!xK$!tB-!t8+!#~K+O2S3=!u_-!t:&;4S3>!t:,?!t:&?Q1{!t2,!t,'!t&1!$+8-S3@!t&5<MS3A!t&,B!t&&B!t&6O!s$6!|<=p+01AQ2fp+01@!|B5!s=,!|E>~!|E;p+01C!|HDv!y#-z!ss$!{a'~!{a8!tb$O1Q!{M0Q34!s>+!{40~!{41!sK'2:Q36!s3&f~!{53!s?&!{84!s>-\!s5,!{>6!sg1!{A&!sU+!sE/!{G,!{'-!xf%Q3:p+01B!xd'C!tF&CQ!zt/!zo0!zV4Q3>!sj0D!sj&D!zT:!z;4Q3A!sg0E!sg&E!z9K!x$2A!x$:A!x$3!vB%!x'4A!x'/AO!wJ&!x-6A!x-:A!x-1A!x-<A!x-7A!x-+A!x-KC!vY'F!tF&F!x-U!sj+G!sj&G!x-R!sg+H!sg&H!x-H!#3?@E!#3?%D!#3?8D!#3?A!tf&!#3B<G!#<dI!yr'C!yr:D!yr7C!yr5D!yr/D!yr%C!yr7D!yr:D!yr1D!yr<D!yr7D!yr+D!yrKF!xE'I!tF&I!yrU!sj+J!sj&J!yrR!sg+K!sg&K!yrI!wl2E!wl7D!wl5E!wl/E!wl%D!wl7E!wl:E!wl1E!wl<E!wl7E!wl+E!wlKG!v?'L!tF&L!wlU!sj+M!sj&M!wlR!sg+N!sg&N!wlF!~^AI!~^&H!~^9H!~^FG!~^?K!~^L!yX%G!yX7G!yX5H!yX/H!yX%G!yX7H!yX:H!yX1H!yX<H!yX7H!yX+H!yXKJ!x''O!tF&O!yXU!sj+P!sj&P!yXR!sg+Q!sg&Q!yXG!wR/H!wR5I!wR/I!wR%H!wR7I!wR:I!wR1I!wR<I!wR7I!wR+I!wRKK!u}'R!tF&R!wRU!sj+S!sj&S!wRR!sg+T!sg&T!wRD!~&AM!~&&L!~&9L!~&FK!~&?O!~&G!y>'J!y>5L!y>/L!y>%K!y>7L!y>:L!y>1L!y><L!y>7L!y>+L!y>KN!wi'U!tF&U!y>U!sj+V!sj&V!y>R!sg+W!sg&W!y>E!w@2M!w@/M!w@%L!w@7M!w@:M!w@1M!w@<M!w@7M!w@+M!w@KO!uk'X!tF&X!w@U!sj+Y!sj&Y!w@R!sg+Z!sg&Z!w@B!}VAQ!}V&P!}V9P!}VFO!}V?S!#<ZK!x[%O!y+/O!y+%N!y+7P!y+:P!y+1P!y+<P!y+7P!y++P!y+KR!wW'[!tF&[!y+U!sj+\!sj&\!y+R!sg+]!sg&]!y+C!vm2Q!vm:Q!vm1Q!vm<Q!vm7Q!vm+Q!vmKS!u@'^!tF&^!vmU!sj+_!sj&_!vmR!sg+`!sg&`!vm@!|qAU!|q&T!|q9T!|qFS!|q?W!#;IJ!xY&S!xY:T!xY1T!xY<T!xY7T!xY+T!xYKV!w+'a!tF&a!xYU!sj+b!sj&b!xYR!sg+c!sg&c!xYA!vV5U!vV1U!vV<U!vV7U!vV+U!vVKW!u%'d!tF&d!vVU!sj+e!sj&e!vVR!sg+f!sg&f!vV>!|/AY!|/&X!|/9X!|/FW!|/?[!|/G!xB1W!xB1W!xB<X!xB7X!xB+X!xBKZ!vm'g!tF&g!xBU!sj+h!sj&h!xBR!sg+i!sg&i!xB?!v$2Y!v$7Y!v$+Y!v$K[!tS'j!tS&j!v$U!sj+k!sj&k!v$R!sg+l!sg&l!v$<!{BA]!{B&\!{B9\!{BF[!{B?_!#8KK!ss,!wl4\!wl+\!wlK^!v?'m!v?&m!wlU!sj+n!sj&n!wlR!sg+o!sg&o!wl=!ui2]!ui+]!uiK_!t<'p!t<&p!uiU!sj+q!sj&q!uiR!sg+r!sg&r!ui:!zUAa!zU&`!zU9`!zUF_!zU?c!zUJ!wU'_!wU+_!wUKb!v$'s!v$&s!wUU!sj+t!sj&t!wUR!sg+u!sg&u!wU;!uCAc!sn'v!sn&v!uCU!sj+w!sj&w!uCR!sg+x!sg&x!uC8!ypAe!yp&d!yp9d!ypFc!yp?g!ypG!w/=e!uZ'y!uZ&y!w/Uf!sj'z!sj&z!w/R!sg+{!sg&{!w/9!tUAg!sl'|!sl&|!tUR!sg+}!sg&}!sg7!x\@i!x\&h!x\9h!x\Fg!x\?k!x\J!vA:i!uX'!%++%3~!vARj!sg&40!sg%40!sg6g01=fQ!#Wi'iO1!s3$!u@%!u=$l!$Nu&f0O1O3i231z!u8$3fq!#bz%bO6!sY0k!$OP+CO1O3g01>Bg01>cS41g01?lS42Q1D!sR$g01A3S4!t:%g01B8S44!$1Y$BUS45Q1?p,1SQ!s0$Q2=!s/&!$Sx&!s5'c!s51e!s51h!s51!%5Z&!s6'!$7g'!s6&g!s61!x[%jO1g01C5S46Q1?O1O3!s$5g01CUS47!s0$D]S48!}r&jO1!w],!xP&jO1Q1lQ1m!s3&O1O4g01EcS49O4S4:O3S4;g01Fhg01H1S4<g01HQg01ICS4=!v|$Q!s-&O4S4>Q46Q41!tv$JLS4?!uC$CO2!#]=$g01JfS4@Q4:!s\+2S4AQ4AO3eQ!wY,!sG$>O4eg01KkQ41Q4;O2O6g01LLS4B!sN05!sF$!tI+O3S4CO4S4DeQ4Dg01MT!sG$!t''lQ!xY%mQ!xT$Q!xO~!xOSkO1Q!xJ>Q47O3Q!x@+k!x@+k!x@+k!x@/!$P7$4Q!x;%EO3Q4Cf0O4Q!v_+lQ4EQ!vL%FeQ4Fg01NcS4G!|[0nQ27O2S4H!%$U9!sJ&9O2S4IQ2>O3S4J!sG6BO2S4KQ2GO3S4L!sG6JO2S4MQ2KO3S4N!sG6MO2S4OQ2OO3S4P!sG6QO2S4QQ2RO3S4R!sG6TO2S4SQ2WO3S4T!sG6YO2S4UQ2\O3S4V!sG6_O2S4WQ2`O3S4X!sG6wO2S4Y!#4&+S4Z!sL6lO2S4[!#7o+!$S?%S4\g01O>S4]O2S4^O2S4!t@$`O2S4aO2S4bO2S4cO2S4dO2S4eO2S4fO2p+01UQ4GQ4JQ4fp+01Q!s4$LQ4ep+01M!s4$NQ4dp+01I!s4$PQ4cp+01E!s4$RQ4bp+01A!s4$TQ4af|!s1$VQ4`fx!s1$XQ4_fw!s1$ZQ4^f2!s1$\Q4]fpQ26O4!s$7!uu,!yZ$Q4@!}9&n!}9~!}9Zl!}9Pl!}9+l!}9+l!}9/l!}90gg01OZS4hg01PcS4iQ!s%~ig01QBS4!$^O$4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O2!#3Z04I!y='gQ4hQ4iQ!sO%<O1S5=!sT4K!sT+g01QaS5>Q5;Q4=Q2FO1O2S5?!sY4M!t/3!s%2!t9%@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5F!s|4O!s|-=Q2NO1S5G!sL4Q!sL01SO1S5H!sL4S!sr1VO1S5I!sL4U!sL,5>Q5F!sR$[!ul%J!sT4W!tH1!%>|'5K!sQ4Y!sQ1CO1!sI4[!vb6!v8%LO1S5MO1S5N!s\&4]O2!s$7S5OeQ5Oeg01RjQ4g!~t&5g01T3S5P!#>s$TSS5QO2S5Rg01U\S5SQ1?Q5QQ25Q5;O4Q45Q5RQ!s=+1SQ5=!s=52AQ5?!s=6IQ5F!s=6LQ5G!s=6PQ5H!s=6SQ5I!s=6XQ5J!s=6^Q5K!s=6v!#B'+!sB4kQ5NO4Q46Q5R!#4K8O3S5TO3S5UeQ5UQ4G!ws$ZQ1\!%JE1!s%~!s%O!$Y=$!s$|S5!|C$WO2S5X!#Ow%!#Km&2=O2S5YQ1\Q2=Q!sJ%ZO2S5[!sM0!%]L,5\Q1\!#:/+!sY%]O2S5^!sY'd!sH$c!sH0_O2S5`!sH'f!sH$e!sH0aO2S5b!sH'i!sH$h!sH0cO2S5d!sH'!%Y>$!#:{'!sI%eO2S5f!u21!%WP,5g!s[$!$[m/1Q1u!vE%hO2S5iO2S5j!sh1!%Vg,5!tE%g!sh2v!sh%lO2S5mO2S5n!w,1np+01m!sh%o!w4$!s8'Q!s[%pO2S5q!~~$S5rO2S5sO2S5tO2S5uO2S5vO2S5wO2S5xO2S5yO2!{?$ZQ5Xg01V<S5zQ1SQ1!u}${!ts$CQ1SO2S5|!u>'!$06%1CQ1X!#Q4,000S5}!sK'!sY$~Q4]g01VdS60!s}%f1O3pB0000i242HapB0124S61Q!sS$!sd'!s~/!sF$2Q!tg%20O2S63Q!t\+20!t\+21!t\264!s|&!tL%20!tL,!tF'5!tF0!sh0!sF$6p-0Q1?Q46g01WHS67O1g01X4S68Q!s3'TS69Q1?f1O2S6:g01Y2S6;Q1?!sE$YPS6<g01Z4S6=!s;'Z_S6>g01[>S6?Q6?g01[^S6@g01\>S6AQ!sQ&Q6>Q!sG$Q!sB%bS6B!sB:]FS6C!#80$^1S6DQ!#P;%S6Eg01^TS6Fg01_;S6G!sA$3O2S6HO4g01_^S6IO7S6Jg01`>S6K!t27f3O6S6LO7g01`bS6MQ6!sH$JO8g01aD!sZ,@O2S6Ng01aff0f2Q4?Q2pQ4<O2S6OQ1AQ2pg01bXf0f2O2Q4<O3dg01c!u&&f1O3O4S6Pi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xK$8i294__p!s4%9S6Q!x9&1OQ37f1O2!xc%!w|%R!xe-8!s+$9S6S!#g@&!#8?7!%Sa'!%[F46TO!%e>$p,1Sp+01iO3i2:7__arith!t|$:i2;7__sat27!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%30!s7$>Q5{Q5}Q61Q62Q63Q64Q65Q!zt-!zb$Q!zj&Q6:Q!zV&Q6<!xQ7Q!z89Q6LQ!z69Q!z1'ccS6UQ1?Q6HQ!z:%6TO2O3Q!z4$dF!s8$!xN%SO2S6VQ10Q1VO1O3S6WO4Q6IO7O7Q!yl+!t=>Q6Hg01diS6X!sz&5WO2S6Y!sm&S6ZO8Q6NQ6P!yP%!yD%!y;%!y3%!y'%!y$+f1!xW%f0Q!x&+O2Q1\f!#8a%6[!y75f0Q1Z!xP-!xE%!x:%!x/%!w|%!wq%O4Q4GQ5[Q5y!s/$YQ5Z!x,~!x,1!vk@!w\%NO2Q6FQ6H!vc&Q6L!wULE!xT%ePS6\!xr02!~Q$]O3S6^!xR'!w`Q!w^$Nf0O2!}i,Q2:f1!t&&_!#7X/!w`-Y!%]W$+01j!waC!|T~!|TO!vU$FQ!{tU^Q6XQ!{d+!{aWf0!{Y,Q6_!{Z$!vu9Q!vuM!{X&^Q5x!s/$\Q5]!{X~!{XNE!vO$!{P:J!z`T\!$vr%!z`$!#9A6f0Q1b!#Fl'p+01h!zR^!tH'?Q45Q67g01f3S6`g01f_S6a!#76$gHS6b!s1%h!#lr$SO2S6cg01hZS6d!se$kO2S6eO3Q!s\$Q!s<&iQ4jO!uA$!s6%jO2O3S6fO3g01iCS6gO2!wp'O3S6hQ!#AB+ioS6i!tE%jMS6j!wI$f1Q!s;$!s+'9Q1?f2O2S6kf2Q!sK&O4!s2/S6lO4!#5D}sO2S6m!|}$!#AD$1Q17O1S6nO2S6o!y0+!#A?84O6S6p!yK/!toQ!s|95O6S6q!u5B!#<R%g01jkS6r!s4$VQ6oO3S6sO3!#3G;ZO8!{>Ci2?4__x!#t~$?!{L%i2@4__p!s:%@!z;0!#7B%sf1O2f!#xq$f!%yH%f!&&d%f!$#V%!#<<'2!#3`,S6t!|84?!|>%!s+$@S6uf0Q1^Q1x!#N'-!|T-c!|Y%6!#46G`Q5wQ4GQ1dQ5_!|m;Q!#43X!wy@V!#<F1!#3oKS6v!w/$PQ1Sf0!#3b3S6wf0!#S$'p,3PV2O2!#3]e!~0,!}h'lf1!}R,!}Mx!}B/8O2S6x!vN+!|w^!|\JQ!|W,xO3!|Ta!|L/!|D%Q!{-%d!{-2c!{-2g!{-JbQ5v!{-$fQ5a!{-<6vQ!y5%e!y5+HD!y5{!s+%!#8;%2Q6kO4!yG~!yG%!#7n$!%6_'6y!yW-FO2S6z!yW~!yW>z!yWu!#6u6!uo%!#6z'!#6JBf0Q1fQ1|!#\b-e!z?,bp+01f!z?JdQ5u!z?$iQ5c!z?=QQ!#SG+!#_j+2<!#8_%!s9+p+01e!#Hq~!#Hqo!x_+]!xTA!#Q5Z!v>+O2Q!#Q':i!vZQ!w}&fQ5t!w}$kQ5e!w}Eo!#dD+p+01d!#F/g1!#F5+Q6`!#EM0mO2S6{!s:1lO2!s7'eQ6fO3O3S6|O3Q!#EZ0!#4>8!#4D/4!#ES/3O2S6}f4!#4R+O4!s4/f1!skF4O2S6~!sk5!s_/k!s|0!sQ0!#5nE!zHFGQ1?Q2@O2S70!s4'HO2S71!z^&!#F]&6nO1O2S72!#?n3!#MopFQ71!#GeA6O6!tNF!t7F0!uBb!tm97O6S73!~fJ72O3Q6X!#8<=!#8@Ji2A4__x3!s4$Ai2B4__x4!s4$B!#8\<!s%%PQ1[f2f3!#Xt&!#mH%!za$74f5O2Q74Q1Of8Q1\Q1[f3f4!#Hg/4!#UI0!s+5!#9L0A!s+$B!#9X2kQ22Q1~Q1}Q1n!#3F0_p+01`p+01a!#3U$:!#4cGjQ5s!s/$gQ5i!#V;~!#V;Lm!#^e>J!#]uVs!#V;C!#Dg,p+01c!#]h~!#]hu!#C2$wO2S75O!#]sQHQ!#fd+hO!#4l&!#]{Zw!#fV,h!#]z:t!w4R!zj&nQ5r!s/$kQ5m!zj~!zjNy!zjt!#EN%!zoC!#E?,p+01b!zo~!zo}{!z,,!zlWl!se+S76!zo[{!zo-l!zo;y!w4R!zo&qQ4]!s/$oQ5pfA!wJB!#CH>b!s+$c!#C=&n!#rX$!#bi%kN!s-%l7Q1?Q2Z!#Nq%Q6{O3Q6|!#MF$!#CVR5!#Bc%5O2O4f5!sD'}f5!#Bm/!si2k!sE/!s\,~!s\1!#Qh[!#>tCoQ6FQ!#5Z7!#A;V!#Ct$CO2S77g01lXS78Q6E!#AKJ!#E4J1GO2S79Q6H!#E%%s!t0g77Q78Q!#s6$79!uC'?O2S7:O3!u:h!#DS$:!sr376!#Bu&!#T9MA!#Bg$i2C4__x5!s4$C!}k1!s%/Of5Q1Pf1!#9h'AQ1?f4Q1CO3!#C5%6!#dc$_Q1Sf3!sK-6Q2:f7!{?$!sQ%Cf6!~a%5!~a1!#C1TC!#;&-36p+022O1!$[2$22O1p+02!&a%-2n!s?,!#];$kfBfRfVO;!#3gC!$KE8!$4>-g01m?S7;!$KE%o!$KE~!$KEXm!$KEOm!$KE'm!$KE'm!$KE-mO1!$KE+7<Q5:O2S7=!#vt$7!$;?$O!$;`07;Q7<Q5<O2S7>!sO&>!sO>@O2S7!%j6%7?!sO>AO2S7@!sO&@!sO>BO2S7A!sO&A!sO>CO2S7!%jU%7B!sO>DO2S7!%e@%7C!sO>EO2S7!%d}%7D!#D,$!sO8LO2S7!%de%7E!#<h$!sO8MO2S7!%a[%7F!sO'!$G58S7GeQ7Geg01nDQ7<Q45Q5Pg01oNS7HQ1?O2S7IQ5SQ!s4$Q5:Q5WO4S7JQ45Q!s@0<!s@&K!s@4@!s@&L!s@4A!s@&M!s@4B!s@&N!s@4C!s@&O!s@4D!s@&P!s@4EQ5hO4S7Q!s@4LQ5lO4S7R!s@4M!s@&SQ46Q7IO1S7T!|/7S7UO2S7VeQ7VQ4!#9C$!wX'!|E+o!|E+o!|E+o!|E/oO1O1S7WQ4jf0O6S7!%EJ%7!%EJ&i2D1xpB112DS7Y!t1$!t7O7W!#{:&!t,%!%D|%7!%D|,!t$$[!t$Xk!s{%!%@\%7\!s{2]!s{Xl!s{%!%>V%7!%>V,!s{$_!$CH$7`O2S7aO2!#B^$omS7b!t',f0O!#w}$D!tN/g021FS7c!sN1S7!%6^%7d!t90eQ7YeQ4GQ7[Q7!#Cu$22YS7e!u0,!t5<42S7f!sN1S7!%2Q%7g!vE0eQ7[!t5%]Q7`Q1?Q7e!v0,!t09Q7f!sI1S7!%2j%7h!t'3]!t'%_Q4]!t'$bQ7W!s|;c!sB&S7!%2x%7i!v13_e!#;D,!xN2g025ES7j!#;;$21!#;;~!#;;Xo!#;;O!zd=!#;/'k!}o%3S7!%3H%7l!vP0!{h37jQ7k!}I-3S7!%0h%7m!x$0!s_:k!sZ%!%0X%7n!sZGl!sZ%!%0K%7o!to1!#8o+S7peQ7peg026K!x2&0!x2~!x2Zn!x2Pn!x2+n!x2+n!#7$-n!#@G,Q!#8[14jQ3<!s=6!x,%Q1{!sB6k!s=9!y,$4Q!#9B,2S7qeQ7qQ26g027U!$p7$20!wz$6Q5Pg028_S7rQ2pO2O1S7sO4S7teQ7tg029fp,2fxQ1Dg02;3S7uQ4sQ45!$Jl$Q46Q2pO1O3S7vg02<?S7wQ5TQ7UQ7sp+022!xB~!xBS20!xBAS7xQ47!xC+!sU$!xC$!s0%>!s0'!xC'20!xC+Q2!%-h%21Q2gg02=HQ4=Q2hO1S7yQ45Q5QQ4h!x?%!s4,!$86%!s9'5=!sB-l!sP0m!s40n!s40o!s40p!su,;!s=-r!s=,N!s='!${6&!sK+u!s40v!s40w!s40x!s40y!s40z!s40{!s40|!tU,?!s/'F!s/'G!s/'H!s/'I!s/'J!s/'K!ss,55!t%/56!s407!s408!s409O!xv$5Q!$bU:!s$MS7zQ46g02>RS7!ua$iQ5M!t<%7IQ!#FH'!#F7'!#E~'!#Em'!#E\'!#EK'!#E:'!#E%'!#Dp'7SQ!#3D4!$Rv$5V!#Cl$|!#3Q<!sB8k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!xh952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=%!#M18!s$cQ46Q7r!~i&PQ7rQ7rO2!s6%!s>-!s%&QQ1?O2Q7HO2Q5QO2O1O9S7}Q4CQ4?!#<5$?YS7~Q68!%1+$2S80!uA$!s9+Q!sU$O4S81O2Q1AQ80g02@cQ1DQ!#<F%<Q7vQ7wg02AeQ2e!#<9$g02C2Q1?Q7xO2Q7sO5Q!%29&8Q81O3dQ6Og02CRS82Q16f0O1Q16f1O1Q1!$u4$6f2O1f1f0O!&Hs$?g02D0S83f3f2O2Q!s/$1O2O3S84!#^E$!sN%Q8!'1m%!s/%0!#_9$!sx$3O1!sA$!%<>%S85Q84!sB&4O1!t$$!sB&g02DZf2!tO%f0n20010!s#$12!s-%0i2E2b!#JM$Ei2F2b!$al$Fi2G1n!s1$GS86Q!uW485pB112E!s+$F!s+$GS87f0Q1<Q2fQ28Q2eO1S88Q!%6|$2e!wC%!uR$!sK%!uT$Q1<Q88O2O3dO4i2H1HpB212Hf4f3!u1&L!%@M-g02E>S89!#FA%3!#FA~!#FAW21O!#FAM!sT$!#@|$1!#@|'1!#@|-1!#_b-8:g02FDQ7}O1S8;!yo%OQ2o!$h&$Q!'8^$2GIg02HRQ5Tg02I[O2Q8;O2O2Q2sO3S8<!$|i%!%C$&25!%C$4!w1%J_S8=!#F:%2Q8:Q7}O4!%Dp323!#Bd%2!%Dp38Q4@Q!u+$Kd!u+&>O2O1g02LgS8?Q8!u|$2g02Mo!sG&@O3!%EI%!#L%$!zE$1!%Kz1!xp+4!xp~!xpZ2!xpP2!xp+2!xp+2!xp/2!xp0AQ!xf0!x;56!x;8Q!x6+3Q8A!x6:4!x6&3!x6:AQ!x+%Q8?Q8A!ss&!wu9!%K9?25!t7&4!%K97!s=&O!%K9>23!v4$!%K9827!%K9F!y^16!y^~!y^Z4!y^P4!y^+4!y^+4!y^/4!y^0B!y^C8!y^B5Q8B!y^:6!xM&5!y^:B!y^/B!ss&!y^3!wd07!wd~!wdZ5!wdP5!wd+5!wd+5!wd/5!wd0CQ8;f1!wd6!#>p%!wj&9!wjB6Q8C!wj:7!wj&6!wj11!wj'C!wj/C!ss&!wj1!~BA9!t/&8!~B98!~BF7!~B?;!~BF!yV+9!yV~!yVZ7!yVP7!yV+7!yV+7!yV/7!#^%-8;f3!yS86!yS-<!ySB!vZ':!vZ~!vZZ8!vZP8!vZ+8!vZ+8!vZ/8!}20D!|@::!{7&9!{714!|@'D!|@/!v`&!|@3!wX57!wX-=!wXB:!wX&;!wX~!wXZ9!wXP9!wX+9!wX+9!wX/9!wX0E!wX:;!wX&:!wX15!wX'E!wX/E!sP%!wX0!#4p@=!t,&<!#4p8<!#4pE;!#4p>!%5O$8F!#4sA!yG29!#O~$F!y>>=!y>&>!y>~!y>Z<!y>P<!y>+<!y>+<!y>/<!y>0G!y>:>!x7&=!x718!y>'G!y>/G!sP%!y>1!v|/>!v|&?!v|~!v|Z=!v|P=!v|+=!v|+=!v|/=!v|0H!v|:?!v|&>!v|19!v|'H!v|/H!sP%!v|-!}:A!&sG%2!&sG82@!}:F?!}:?C!#?+F!xh'!%[w%2A!xh~!xhZ?!xhP?!xh+?!xh+?!xh/?!#?4-!xe9B!w`&A!w`1<!%T=&!vH$B!vH~!vHZ@!vHP@!vH+@!vH+@!vH/@!|20I!{R/I!v=%!{R0!vd3C!vd&B!sH$S8J!vg+=!{$$hO1S8K!sH,O3S8Lf!%HU$D!su&!s[3!wD+C!wD~!wDZA!wDPA!wD+A!wD+A!wD/A!wD0MQ7y!wD+M!z>&6Q7{!~^%!wI:D!wI&C!{/1>Q!w>%!s=%!#3%&ef0O1Q8LQ86Q!#cv'iQ8K!#cn&h!#cn2i!#cn+K!#cn%!#ci$!#49&4!sM$h!#~i$O3S8N!s7%O2dO3S8OQ8KO3g02OVQ1=Q8K!s[$!u;3F!u;&E!y^&P!u>+@f0!s?,O3i2I1b!yU$If1Q2if0O6!su5!&v}%2!&v}1?!#6u%!&v}&g02P4!#7d=G!sm&F!#7d8F!#7dEEO1O1S8Q!#7g:I!#A{$R!#7j<f@Q4G!|9'!v6-!tS&E!tS-!'wh3@O4S8S!th-3f@!'Ke,!v&$!to%T!to33fB!#IQ,H!#9^6S8UO2f0Q4GQ8SQ8Ug02PN!tP1!vE$f@Q46Q2oO1S8Vp+02@f8Q6OO9g02Q`!tf,4Q15Q2kQ26Q8N!s2%!y[&WQ2oeS8XO2S8Y!#3&/F!#3&~!#3&XD!#3&OD!#3&'D!#3&'D!#3&-D!#3&,g02R>Q7zQ8X!y9$1Q8Tf<Q8XO1!}w$=Q8TO2!&'M'8YQ!xG$!%z%,fA!xn%!zP53fC!#Hi$!zJ2!#I9$2tf;f1g02SCf1Q8VQ2rQ6Of0O5O2i2J2Hr!zl$J!s+$0O4i2K3A1!%Qe$K!$<@$i2L3Hms!s9$L!#3J$i2M4__rc!s4$M!sb$Li2N4Hinv!s4$Nf1f0O2n211100001012!s/$0!#9:$Hi2O3Hf!tK%O!sSEP2H!'~`$P!sRC!}3&!sL&0!sL-12D000i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!vB%Vi2W3Hs!v$%W!&4`@m!#4E$1l!#4E7!s=&!#4E?!&$c%!&4`9o!#E'Bei2X3I11!t{$Xi2Y3Hh!#7;$Yi2Z3Hp!s3%Z!wVE[3Hw!sS%[!w17!sS1\3Vsl!s3$\!sSE]5Vlook!s5$]!sUE^3Vih!s3$^!sSE_5Vins!s5%_!sUE`4V!xc$012`!sTEa4Vst!{7%a!sTEb3Vwm!s3$b!sSEc3Vh!sS%c!sSEd3Vs!v0%d!sS=i2e3I16!sM$ei2f3I1!${A$f!sZ+0!t/;g3I1!${|$g!t\Eh3I1!z>%h!sSEi3I1!$`y$i!sSEj3I1!s3%j!sSC!s+$X!v+?k3P2!v+%ki2l3P2!tU%l!sZ'1!v+<m3P2!vY%m!sS+!u&<n3P2!vY%n!uWEo3P2!vY%o!sSEp3P2!$%{$p!sSEq3P2!s3%q!u&Er2P!tT%r!t#Es2P!$fC$s!w3?t3HL'pB212t!#6/<!+=b%<Q2e!#??&<Q2eO2dO3Q1=efE!#6D28O!s>-!#6E53f0Q8W!#Az&fD!#6I:fH!#6FEu4Lil!#8Q$ui2v4Lai!s4%vi2w4Ln!s4&wi2x3Lh!#90$xi2y3Lw!s3%yi2z3LIN!s3$zi2{5Lstrm!s5${i2|3LHD!s3$|i2}3LPV!s3$}i2~2LW!s2$~i302LSpB2130i313Lsp!s3$1i323Hz!w\$32i333HIV!s3$3i343HIL!s3$4i352H!s2%5i362HK!s2$6i373HRI!s3$7i383!#5-%38i391s!s1$9i3:1m!s1$:i3;4reg!s?%;o").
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
      | rewrite arr_len_set; subst s1; dsred; unfold FillWin6Ap.CSTL in HK; tauto
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb;
        match goal with K : arr_len (ds_prev s) = _ |- _ => rewrite K end;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : CSTL s2) by (apply CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; unfold FillWin6Ap.CSTL in HK; tauto]);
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
          | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6Ap.CSTL in HK; tauto
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb;
            match goal with K : arr_len (ds_head s) = _ |- _ => rewrite K end;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : CSTL s3) by (apply CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6Ap.CSTL in HK; tauto]);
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
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells DPImg.psegs m HD 2 2 hs (pb (ds_head s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead). intros i Hi. symmetry. apply pb_get; [|rewrite Khl; exact Hi].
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
  ltac2:(KReplay.run1z (kr_t_FillWin6Cp ()) [] "#-M#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005mS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g0078S1B!sL$f1O2g008ES1C!so-2dsf4O4g00ACS1Dg00A^S1Eg00>7S1Fg00aTS1Gg00X9S1Hf!u[&I!ss$FKS1JQ1Ig00B:S1Kg00@eS1L!v,/MQ1LQ!v#%NO2S1OO2O2Q1DQ1EQ!t-$l8S1Pf4O1O2!s:$!s2$Q!sk&!s%>:!t-%QO1S1RO1!s$'S1SO1S1TO1S1UO1S1VO2!t{$<BS1W!wB%dKS1Xf7g00eMS1YQ15!t>'!xW$ZO1S1[g00f0S1\g02O3S1]!sL$[O2dO3S1^!sy$fLS1_Q1Pf5!tJ$3g00>Ug00?]S1`!u911!s+1!s%2!sM/!vV&aO1S1bO1S1c!uS,O1S1d!s5/!s9%e!t:7!s/%dO1S1f!sW3g!tk:!sO4h!sO1!tY+S1i!zRB3HFWO<!xW'i!sJ$O2S1jQ1E!s3$Q1KQ!y4&!v+2!ux&kO1S1l!s2%mO1S1nO2S1oO2S1p!wE$BWQ1`Q1eQ1gQ1hQ!taRFp,1SO2S1qQ!{V$C^S1rp,1Sg00D;S1sO2Q1o!yS&ED!t9\J!{M%FgS1tp,1pO1O2S1u!tR$rQ!s:'g00H0S1vQ1Mg00HMS1w!sq$!sT%x!tZ&S1y!t]$Ih!up`g00K0S1z!t],{!t]'!s:&Q!tA+!t>$L7!t>cM?S1|!t>,}!t>'!s:&Q!up'NFS1~!up,20!tU/Od!tUcPnS21!tU+2!#3x$rQ!s:'g00R5S23!tC/S>!tCcTFS24!sI$!tD%5!y'$rQ!s;+g00ULS26g005OS27g00V_S28Q1H!v%'1S29O2S2:!xx'2;!tl$YRQ!y@+Q!vX+!s,$g00Zj!u2WS2<O4!u7'LQ1RO1S2=Q!zP/2>!sC$!tH,LQ1TO1S2?O2S2@!ti$\2!ti<Q!t023!sH/O2S2A!s@$!s8'Q1VO2S2B!s}$]J!s}C!w=&^a!v^1C!se$`=!tdIFQ1G!sf1DO2Q1JQ2DQ1OO2S2E!sv$c1!t]FrQ2CQ!sg$2:O2f?Q!#<r3D!tH&WQ1<Q1XfEQ!#:6+8O1S2FQ1\O3S2GO2Q1_p,1SO1O3!sZ9M!sR&H!sR$g00gQS2I!#6t%!#<G1kO1S2J!#7~'2KO2S2LO1S2M!t,;!sh%Z!sV%N!t:&O!t:$Q!#6A$!t4-1!#9U,!s8/4O1S2PO1S2QO1S2!#=X,!tX'SO2O1S2T!tU>1!tU+U!tU&V!tU&w!x#-W!u?@2P!sL%X!sh&Y!sh&L!#:&,2ZO1S2[!sn=!u;%\!si&]!si&MO1S2^!tL>cO1S2_!s\&`!tG0!vG%9O1S2a!v0'bO1S2c!v-Ab!sQ%d!s{&e!w]'!v1,g00gnS2f!t2&!t,%S2gO1S2h!w:%iO3!xf<1Q1aO1S2j!s]%k!t7&l!u4,!vR&mO3O2!s$/g00hLS2nQ1=!s%$Dg00hfS2oQ1`g00ijS2pp,2fxfG!tA$;!zk4!#B#<!{%'S2q!yZ/rO!yi0s!t{&tfFg00jlS2uO5Q!tD'0g00mVS2vQ1<g02TOS2wg02TmS2xQ1PfEO1g02UJS2yO2g02ViS2zg02WGS2{!#35$fEO1O1Q1FO2!#FO$!u=A!s%'!u'/!u$1|!u$&}!sq:1Q!uZ3~!sX%30n010!s#$20000fFQ2uO5!yS&!#4,20O4S31!yn00!xe'[!sw&2O2S33!xS$!v&$!#4-$6Q15O1S34Q1WQ2vg00n6S35f0g01BUS36Q34!|6-PO1S37!sx$g01C5S38Q34O1S39O3S3:O2g010WS3;O3S3<!t],2f1O2S3=Q1XfIf1O2O3!#M?$i201rpB1120!y}%i211RpB0121O2f0!si,GQ!#6<>HQ2HO2Q!#5M3HQ2OO2Q!#463HQ2VO2Q!#3d3HQ2YO2Q!#343HQ!~v$!~n4HQ!~X$!~64HQ!}s$!}B1HQ!|w$!|j5!sa0I!uA:I!uA:I!uA:I!uA:I!uA:I!uA:I!uA7I!uA9Q!~~-Q!~y$!}V+KQ2tfJQ!}j1Q!}e$Q2wQ!}[%IO1Q2yO2Q2zQ!}L+IO!}L02}Q!|,4J!|,-!{p/!{X+I!{X&34Q!zV+!zM%M!zM/!zH/!zC7K!wb:L!wb:L!wb:L!wb:L!wb:L!wb:L!wb7L!wb:!s_/M!u#:M!u#:M!u#:M!u#:M!u#:M!u#7M!u#7!ya>OQ2tfN!yaBM!ya7M!yaEN!yaCM!ya<Q!yaOO!wH:P!wH:P!wH:P!wH:P!wH:P!wH7P!wH8!s]/Q!te:Q!te:Q!te:Q!te:Q!te7Q!te5!y,>SQ2tfR!y,BQ!y,7Q!y,ER!y,CQ!y,<U!y,OS!w-:T!w-:T!w-:T!w-:T!w-7T!w-6!s[/U!tK:U!tK:U!tK:U!tK7U!tK3!xQ>WQ2tfV!xQBU!xQ7U!xQEV!xQCU!xQ<Y!xQOW!vl:X!vl:X!vl:X!vl7X!vl4!sY/Y!t1:Y!t1:Y!t17Y!t11!wu>[Q2tfZ!wuBY!wu7Y!wuEZ!wuCY!wu<]!wuO[!vR:\!vR:\!vR7\!vR2!sW/]!so:]!so7]!so/!wA>_Q2tf^!wAB]!wA7]!wAE^!wAC]!wA<a!wAO_!v8:`!v87`!v80!sU/a!sU7a!sU,!ve>cQ2tfb!veBa!ve7a!veEb!veCa!ve<e!veOc!uv7d!uv,faQ!#sn&c!vY+27Q26Q27g019YS3>fd!#Rr$x!wR+!sH-;4S3?!sH'!#Z\'!sO6<MS3@!sO'~!sO2g02WdS3AQ28Q1H!sL$1Q29!sn-g02Y3S3BfdO1Q3B!t761w!sB$!tS0!s?%~!s?%!tC,O!#@x+!xo=hQ2tfg!xoBf!xo7f!xoEg!xoCf!xo<j!xoI!wA'Q3>!ss$!x/8Q3?fg!x&BQ3@!sJ'!w}3Q!wx+g!wx5Q3Bfg!ws>g!ws;g!ws<!u35h!u3Fh!u3Ch!u39h!u3>h!u3;h!u39!y~>lQ2tfk!y~Bj!y~7j!y~Ek!y~Cj!y~<n!y~S?!ss$!wTCk!wTCk!wT9k!wT>k!wT;k!wT:!te5l!teCl!te9l!te>l!te;l!te7!y9>pQ2tfo!y9Bn!y97n!y9Eo!y9Cn!y9<r!y9S@!ss$!w-@o!w-9o!w->o!w-;o!w-8!t?2p!t?9p!t?>p!t?;p!t?5!xE>tQ2tfs!xEBr!xE7r!xEEs!xECr!xE<v!xEI!v`+r!v`9s!v`>s!v`;s!v`6!s{/t!s{>t!s{;t!s{3!w[>xQ2tfw!w[Bv!w[7v!w[Ew!w[Cv!w[<z!|zL3B!tn$!vD;w!vD;w!vD4!s]/x!s];x!s]1!vy>|Q2tf{!vyBz!vy7z!vyE{!vyCz!vy<~!vyL1w!tn$!u~8{!u~1g02ZLg02ZiQ27O1Q!#5[&O1!|D&|O1O1S3CQ29f9O6!so&!#6#%CO2Q2:O3f|Q!$>EU~f}O;Q1Dg02\9S3!$4s/p+01@!sr%!sm&f~O9!sS%]?S3E!#se&!s|-+01@O4!sJ%^KS3F!s8$Q!$$&'iO2S3GQ1i!wE&F!t3+Q1s!s:0!$5O'!#Ed'!s?+z!s?;!$32&20!s?1!$1t&Q23!s?$g02_PS3Hg02`X!vL3dsO4S3I!vi&!uG$!{}%<g02acS3J!y%$@!sG%f0O1g01`bS3KQ1?O1S3LO3O1S3MQ!sP++01Bf1O1Q!sB%!#u,&21x!yZ$2!wS%!t:%1O2!s$3!|7=p+01CQ2t!t0$!|=Ap+01A!|@6!s>&!|CB!t/,!|F=!sp+!|I7p+01E!|LF!zA5B!zA0!t3%9!tR$!z?:C!$08$!xk%CQ!z,4C!z,6C!z,;C!z,;C!z,;C!z,4Q3HQ!yg/C!yg'Q!y;2E!y;4!y63C!y67g02b<!vU3D!vU++01Cg02cES3Ng02c`S3O!sTAO8!|3%dlS3PQ1`!sH'p!v},g02f8S3Q!sD<gBS3R!sD<hLS3S!sD'!vO+!#4Z%1S!zV&CO1O6g02iXS3T!sr,2zp!sG-4!u}'f1O3O9g02jbS3U!t'+!$3w&FO2S3Vg01PcS3WQ!s%7g01QBS3X!#6n$YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_!u++O5g01=fQ27Q3V!s+$!tK'Ff0Q!sO0i231z!{T$3f0p,1Sg02keS3`!$$?%6!sb,E!u+$!t522lF!t%'!vS<EO1Q3NQ!v}+!sP@O6S3aQ!v{+F!v{/EO1O4S3bg02mSS3cQ!x>+F!x>'EO4S3d!{I$aQ3bO2S3eQ3cQ!y-+!sP1f!sP$dQ3eO2S3g!sP$P!sP8h!sP$fQ3gO2S3i!sP$!zs4F!zs/E!zs$Q3hQ3iO2!ux$D!sW=!#3Q&E!#3Q@F!#3Q-F!#3Q4F!#3Q5F!#3Q:F!#3Q:F!#3Q:F!#3QCF!#3Q:H!#3QCF!#3Q6p+01DO3!s$-!{5/!$G0-Q2!|_$jQ3[!#9?+!$2S$5g02mn!s<,F!|^%kg01V<S3lQ1MQ1nO2S3m!$Ll$Q1MO2S3n!$B6&nO2!s?'oO2!u5+000S3o!sK'!sY$pg01O>S3qg01VdS3r!t&%f1O3pB0000i242Ha!}%$4S3sQ3pQ3q!si'!t'/!sF$tQ!tl&NO2S3uQ!ta,N!ta,O!ta3v!s|&!tL&N!tL,!tF'w!tF1O!tF3xQ27Q38g01WHS3yO1g01X4S3zQ!s3'TS3{Q27!$5:$|g01Y2S3}Q27!sE$YPS3~g01Z4S40!s;'Z_S41g01[>S42Q42g01[^S43g01\>S44Q!sQ&Q41Q!sG$Q!sB%bS45!sB:]FS4!#e|%^1S47Q27!#6W$48g01^TS49g01_;S4:!sA$3O2S4;O4g01_^S4<O7S4=Q!t,9Q!t$$Q4;g01diS4>g01dFS4?!s<$!t9%MO2S4@Q10Q19O1O3O4Q!s{%AO7S4BQ3KQ42O1Q4BO8g01aD!t7,!tY$Cg01aff0f2g01JLS4DQ2vg01H1S4EO2S4FQ1!$:C$1bXf0f2O2Q4EO3dg01cD!ud%f!tF$S4Gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y&$8S4H!su$!$Jj%f0O2S4IQ1Jf0!$J\$4JO!$^D+!xe$4KQ1Jf1!sE$!yW08S4Lf0!|~,K!|~$4!~D$GO2i297__arith!tX$9i2:7__sat27!s7$:i2;!s7&8!s7$;i2<!s7&9!s7$<i2=!s7%30!s7$=O2g02oBS4N!#KU$g02o[S4Og030;S4PQ1NQ3kO2!$Zc,:O1S4QO2S4RO2Q!#4i$!#Q=$k!s4$O2g031D!#Dx%GO1Q1LQ2gO1S4S!sB%fS4T!}<$!sH+4SO2Q1EQ4S!s;,O2!#Fp+!sJ'O3!s:,H!s^'2vQ!sv/I!sv7I!sv%!#HO>N!#HO%MQ2uO5S4U!#HR5f!#HB3L!wk%V!|N&WO1S4X!#HK<M!#HKEL!#HK>P!#HK8S4Y!#HN,1!v+,J!v+&g032JQ4M!tv$g032lS4Z!x#&!s<%3Q2{!sG'O2Q4W!vw$!sJ'!ug+M!ug%[!sY&!vp?R!vp&Q!vp&\!vp5zf2O1!vK;Q!vKFP!vK?T!vK;]!vK1!uX1N!uX%^!uX$S4_g01>BS4`g01>cS4ag01?lS4b!#<=%Pg01A3S4c!u%$g01B8S4d!{w$6Q27!#D-$6Q27Q2L!s/&!#?@'!s5&z!s51|!s50!#=@'!s5&!$\;&!sT'!#WA&!s6'~!s62!vE$O!s6,!u]'O!u]%eQ38Q27O1!#>m/!s$+g01CUS4f!s0$D]S4gQ3>!sx+@!s0+?!s0'!$]d$!t-'O4g01EcS4hO4S4iO3S4jg01FhS4kQ3;g033OS4lg01ICS4mQ2bO1S4ng01OZS4oQ!#IX9!s%p_O1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO4S5CQ36Q4ag034AS5DQ4oQ!sq%EQ1FQ3_!s7$!si$FO4S5G!sU%Q5DQ5FQ2FQ3[Q!vw%!sz%HO1S5IO4S5J!sP&!w`'5JS5Kg036<Q4Qg037EQ1NQ5IO2S5LO2S5MQ4mQ1FO1O4S5NQ38Q4aO1O3S5OO3S5PO3S5QQ3mQ3oQ3sQ3tQ3uQ3vQ3wQ!#Aa&Q3yO1Q!#AW%Q3|Q!#AC%Q3~!#?C8!#?Z@Q4>!#?J%4SO2S5R!#?@%!#?8+!sfC9!sf&2bO2S5S!sf&O8Q4CQ4G!#>b$!#>V$!#>M$!#>E$!|g$Jf0!#9o&f1!sg$!#=s-f0!}A&TO1f9O2!#=Z$!#=O$!#=D$!#=9$!#=-$Q1Eg01JfS5TQ4iQ5BO2Q!s1%4nO2O2eQ!#4-+!sG$CO4eS5UQ4`!x1$jQ5GQ5Pg02OVS5V!#46&27Q2nQ3z!#]y$5WQ5W!#6U&>Q5WO1S5Xg038NS5Y!t,&RQ1_!#KK$_O4g039OQ5Wf0O2S5Z!#>9&g03:1S5[f0O1!#RG+3O2i2>2bs!vB$>!#6q%3g03:nS5\!u5'!#S#2!s/+f:Q!u0$!s@-7!#7R%!sI+0O3!s|%!y}Z!#FBDlXS5]Q4;!y`'!xv@S5^!ts+f0!tl%1!s>$_f0!v8,1!xkB4O!uj,!#BW%vQ2Fg03<9S5`!#4a$5aO2S5!ze$cO2g03<YS5d!s_,5cg03=<S5eQ1DQ2!$iJ$!sC,O2S5f!#Er$!sB2!t@-!#P+$5gO2S5hO2S5i!t8$=gS5jQ22Q5f!s+$ig03>PS5kQ22Q22Q4Dp-0Q22O2O3g03?6S5l!w}$7!t7$7f!#Mh$!tE%7!yW%?[Q1Jf1f0O2O1i2?1y!sJ$?!sP%S5m!y75Q4D!x{/O2Q5cQ5hg03@9S5n!t@&!s%/1K!tL/!s19!sJ$!xm$D!th%@_S5o!tv+ABS5pQ1K!ty&4O2i2@1m!sc$@i2A1n!s1$AS5q!ve$M!tt&1MO2S5rQ5bQ5gQ!tl9v!tlFv!tl/Q!tg'Q5pQ1v!tb,!t]%!tX's!x9%!vN'!xB$tQ5a!yj%AfS5ug01oNS5v!t\,5`Q5`!tT:5v!tN'`f0O1!t>&2S5w!~$$FQ5tO<OBOBO<O6!}Q<!#TS$5gO2!#TP+!s4$!#TP$5h!#TP0!#TM/5g!#TM2!#TJ/!sb0124Q!#9dX!#Sc7Q!#RZAg01ccS5xQ!#9I%!vo%KO2S5yO3Q49Q!#Rk%!#R`$m!#;y$z!#Rc&5{!#:N-!tPX!#;P&!t5+;O3S5|!#:k&!#:mHDQ4I!$u'$f0!u5$!$z-$5}!#3;$!#Q}&4R!#Q}2!#5@,p+01J!#;2Bi2B!#QK%!#5n$Bi2C!s7&!s`%CO4O3O6O8Q3VQ!#e;,2nQ!#:a-5XQ!#:T'QQ1_Q1rQ5TQ!#Hg$RQ!#Hb~!#HbWPO!#Hb3!$tQ$5~!#Hb@Q4fO3Q!#HX'!sn$@!s0+?!s0'!#HX'!s|%60O4Q4hO4S61Q5E!#Tj$2!#=o%Q!#=c+Q!#=^%5TQ61Q5FO2S62O3!~B&>!#?b5GO4eS63!#?b,JQ5OQ!#=y+Q!#b>$4eQ4ef9!#=l%4eQ!#=f'5~!#=`E5^Q5_!#Xo-T!uN%4!#<>F4e!#:v/5`Q3[O1S65O2S66O2S67O2Q5dQ4eQ67Q!#;{$!#3R$4eO2S68Q1J!sC%O2S69!{k%!s<+!t&/1LQ17O1S6:O2S6;O2S6<O2S6=O2Q5jQ68Q69!s+$=Q5k!s/$8!#;x%68O2O3Q!#;s<5m!vc%!#6|%4eO2Q67Q6<Q!#;5^!#:H'5rQ66Q6;!#:=_!#9d'5tQ65Q6:Q5uQ!#9OKwQ3[Q6:!uW&6:O2!#9?K6;!#9?-!s4$!#9?$6<!#9?=6;!#9??!sb0124Q4HQ!#`50V!zD%!}A$R!#5BB!#57$!#5+1!#4vE62Q2!}d&[!}d?IO!}aAJ!}a$?!}a-!#Nv'!v|;g03BKQ!#aA$!uk+S!uk%@O2S6AQ4RO2S6B!vQ'A!#_c$1F!s?&C!s4'O!sm3U!sm%DO2!#9>2000S6E!xH&4QO2S6F!xK,4Q!xK+4R!s\3G!xN04Q!#l636H!sH&6C!#l-/6Ip-0!zc&36Q3yg01f3S6Jg01f_S6K!#=s$hZS6L!sJ$XO2S6Mg01kNS6N!sD%l!{M%f!%%U$2S6OQ!sT&YO2S6PO3S6QO3g01iCS6RO2!t9%Q6JQ!t/$Q6QQ6MO3Q!sB%!#@B$O3O3Q!#m]+ioS6S!t=%jMS6TQ27O1f1Q!s;$Q!#mx$2O2S6Uf2Q!sE&O4S6VO4S6W!#Sj`!#m$$4O2S6XQ5]Q48!#@G&6Y!#@E'!t$9g03C<!#U,W!t61ZQ6YO7S6[!t>B!#At;!t<@8Q49Q6X!t<&g01`>S6\!sX7f4O6S6]O7S6^!tY+6ZO8O8!#B@Bi2D4__x!}_%Di2E4__p!#mj$E!zC,!#PV$1!#bg$6_Q4NQ6_!s<&!#kA$O2S6`!#mv+3O2f!wa$a!sL&3!sb&b!|1/!#C3-!s+$D!s+$Ef0!|b$!}S'W!}S%c!#o/$6dQ6c!}y,6c!}j&f8f@!~p%6S6e!#5TLi2F!#Ck%3!s7$F!#4~&!#X?$M!#X?+!#\R%2O3S6f!#5$3NO4eg01KkS6g!#5&$O2S6hO6!s$%g01LLS6i!sZ/!#^O%CQ5QO3O4S6jeQ6jg01MTS6k!sk$!t2'QQ61O3S6l!s['N!s/'!#^l&!#_G+C!#^@+O3O3S6mO3S6nf0O4Q!tO+QQ61Q6nO4S6oeQ6og01NcS6p!#i1%!#i-$SQ2GO2S6q!%-B9!sJ&HO2S6rQ2MO3S6s!sG6!w~$tQ2TO3S6u!sG6VO2S6vQ2WO3S6w!sG6YO2S6xQ2[O3S6y!sG6]O2S6zQ2^O3S6{!sG6`O2S6|Q2cO3S6}!sG6eO2S6~Q2iO3S70!sG6lO2S71Q2mO3S72!sG532O2S7!#m&,!$v^%S74Q3qO2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2fzQ6pQ6sQ7<fv!s1$uQ7;fr!s1$wQ7:fn!s1$yQ79fj!s1${Q78ff!s1$}Q77fbQ6pQ70Q76f^!s1$2Q75f]!s1$4Q3qp+01KQ1\O4!s$5!uO,!xf$!#L%+S!#L%~!#L%XQ!#L%4!${_$!#K~?S7=!#L%1!sn$@!s0+?!s0'!#L%'!x9%4S7>!#L%$7?Q5EO2!{w16r!vN&7?Q4oQ59O1S7@!sL4t!sL+g01QaS7AQ5EQ4mQ2SO1O2S7B!sY4v!t#1?O1S7C!sL4x!sL-mQ2ZO1S7D!sL4z!sL01MO1S7!uA5|!sL-n!sD4~!sD,7AQ7C!t>$h!u4%F!sT371!t@1!%BP'7G!sQ43!sQ,5!u}'3q!$2w4O2S7HeQ7Heg01RjS7IQ7?!}=&6g01T3S7J!#@$$TSS7KO2S7Lg01U\S7MQ27Q7KQ2FQ5EO4Q36Q7LQ!s=+1MQ7@!s=52NQ7B!s=6UQ7C!s=6XQ7D!s=6\Q7!tA62_Q4n!s=6dQ7F!s=6kQ7G!u-6[Q5!to$8Q7L!{a9S7NO3S7OeS7PQ7OQ6p!wA$qQ1Jp!%Lt0!s%~!s%O!%$M$!s$>S7Q!sIC!s$AS7RO1S7SO2S7TO2S7U!v1$!#Sz&2LO2S7VQ1JQ2LQ!sM%WO2S7X!sM0!%^h,7YQ1J!#5a+!sY%ZO2S7[!sY'{!sH$z!sH0\O2S7]!sH'}!sH$|!sH0^O2S7_!sH&!#jI1!sH%`O2S7a!sH'5!sH$!#6U'!sI%bO2S7c!u21!$Uj'2S7d!tG$!#6z'!%Nb%!#M|$7eO2S7fO2S7g!sh1~!sh-h!sh$~!sh2!#Xq$7iO2S7jO2S7k!sh1Pp+01R!sh%lQ!$+d'RO1Q!s[%mO2S7n!s[1!#8A&R!t'%oO2S7pQ1JQ7oQ1LQ7QO1S7qO2S7rO2S7s!#<t%tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2!|0$qQ7T!#QK:!#GJ%!#fQn!#IZ93O6S7}O7S7~!#el+=!#IVB!#I@$S80!tw&1DQ4If1O2S81Q4K!#HP3ES82f0!#eE$!~q8!%R#&!%XO58!%be&S84p,1Sp+01OO3!#HY@!vw~!vw07}!#N,@!#jE183O2!#jB$!#j/'O7S85!#}WL!#~?&!}-$86!#PC&87!wyK8!wy+f1!#iv'!w&+O2S89!#ip$!t0%:!x:7;f0Q1q!wSLO4Q6pQ7XQ7|!s/$VQ7W!{`~!{`1!vo@!#Q=$iO2Q49!#{K,7}!$&2K8Q49g01eP!wg&5yO3S8<!$&7I!w['=!|V,1EQ1if0O2f1!#\V'2If1!#pq$8>!#nK0!wX'?f0Q1p!$OE$+01P!|-~!|-p!$,j$!{s-!w=I8<Q4>Q!{e+!w,K@!{b1f0!{Z&Q1JQ8>!{X$!v{7Af0Q1j!v{M!{V&[Q7{!s/$YQ7Z!{V~!{VN8Q4>!{N<!#8DKB!zl-J!$IM%!zl$!#8H8Cf0Q1y!#@J'p+01N!z^^!#cK1!#b8'g01gH!#cI%!$/r$MO2Q6PO3!#bX&!#c-$WQ3XO1O2Q6MO3S8D!#bj3S8E!wN+!#bQ$!#ba26V!#bW-O4!#4J|2=O2S8FQ49!#by&1Q17O1O2S8G!x5'6]!x5-!tQQ!#>T95O6S8H!#:yHg01jkS8I!s4$@Q8GO3!#;%3!tl+87!#asD!#ak$!z'%i2G4__p!#b#$GS8J!xo0!#6,$2=f1O2f!${`$f!%sp%f!%|:%f2!~?%!~F'f2!~E-S8K!#ac:!s+$GS8Lf0Q1uQ2@!#F=-!{0-I!{5%6!~pH]Q7zQ6pQ1{Q7\!$>8~!$>82@!#:~0!~QMS8M!w/$EQ1Mf0!~A4S8Nf0!#K:'p,3PV2!#s&BS8O!uq<8JQ!w8%{!w82z!w82M!w8J_Q7y!w8$}Q7^!tE=MQ!u?%|!u?+HD!u?FP!#4UG!#3U4!#3[/2Q6VO4f1!#3W+!#@y}!#Xs%2S8Q!#3Z,ZO2S8R!#3Ue!#3:JQ!#35+R!#35n!#3,&S!#3,5!ur&!#32'!~ZETf0Q1}Q2B!#Q/-|!zH,!$X0%!zHIaQ7xQ6pQ22Q7`!zH=0Q!#M@+!$=i,!$3f'8U!$3D/K!#Co~!#CoQ5{O7S8V!x'0!#?7HW!#Bv-5}O2S8XQ!#KA8Yf0Q22!uzQ!wH&cQ7w!wH$5Q7b!wHD2;!#X4+p+01J!#@Ag!#@G6!#@#&[O2!s71!}M$Z!s:'PQ8!$nr%!#@>1!#3d?4!s64!#|-$3O2O4!#3}$!s\9UO4!sc<4!sc%!#4XE!~kF:!v3$JO2S8[!#4?&lO2S8\!$>L%!sG%jO2S8]!#:`2!#{`s8\!#5]'!#AQ86O6!tNF!t7F[!uBa!tm:7O6!#7%J]O3Q4>!#6v=!#6zJi2H4__x!$:?$Hi2I4__x4!s4$I!#7>0^!{s6!#C5$2f3!#RQ&!#~+&4O2S8_f5O2Q8_Q1Df8Q1JQ1rf3f4!#CY/4!#Nx0!#~GBH!s+$I!#8:0`f0Q25Q2EQ2DQ2CQ2:!~]1Ep+01Fp+01G!~l%:!#3zGgQ7v!s/$dQ7f!#Oj~!#OjK!#Jk%!#Ojba!#WX/2=!#OjAbf0!#CX/p+01I!#WK~!#WKt!#NO%?O2!#WSQ!#`E/e!se,!w0Jc!#W[3!tR$2!#`4%e!#WZ8df0Q2>!w7R!zs&kQ7u!s/$hQ7j!zs~!zsNQ!zshe!zs0!#D?&!zxAff0!#D0/p+01H!zx~!zx|1V!zxai!zxTg!zx4!&\4$!zx&i!zx9hf0Q2A!w7R!zx&nQ7t!s/$lQ7m!#H3GPp!$7q$!ti$!s5,p+01R!xT[Q8gQ!u=$!#t4-WO1!t/T!uL&sQ3q!s/$pQ7r!uLD6dQ6!$0#$!zd~!zdTA!z2Xq!z2Ti!z2/!%,4$!z'$q!z'9j!wl+6cO2!vWKO4!$4S9!$4U%!#@P%g01m?S8k!$4W%T!$4W~!$4WXR!s6+7oQ!$YKN!s_$@!s0+?!s0'!$4H'!#wn$!$YH%8lQ58O2S8m!#k2%mQ7SO!%\y&!#|g&8kQ8lQ59O2S8!%:z%8n!sO>:O2S8o!sO&o!sO>;O2S8p!sO&p!sO><O2S8q!sO&q!sO>=O2S8r!sO&r!sO>>O2S8s!sO&s!sO>?O2S8t!sO&t!#>f$!sO8@O2S8u!sO&u!#7=$!sO8AO2S8v!sO&v!sO>HO2S8w!sO&w!}'%2!$559O2S8xeQ8xeg01nDS8yQ8lQ36Q7J!$Wk$O2S8zQ7M!$Wy%58Q7SO4S8{Q36Q!s@09!s@&|!s@4:!s@&}!s@4;!s@&~!s@4<!s@%90!s@4=!s@&1!s@4>!s@&2!s@4?Q7eO4S93!s@4@Q7iO4S94!s@4A!s@&5!s@4HQ7qO4S96Q38Q8zO1S97!|t9S98O2S99eS9:Q99Q6pQ!#@=+F!}5,T!}5+T!}5+T!}5/!$/?$9;Q3Xf0O6S9<!xN%9<Q1LQ1QO1S9=O!$VP$122S9>Q1D!t:Q9;!#pZ&!t0%?!t0&?!#=|%!t$'@!t$XY!s{%A!s{&A!s{2B!s{XZ!s{%C!s{&CQ!uz1D!$1@$9EO2S9FO2!#sS$omS9G!t',f0!$\-%2!tN/g021FS9H!sN1S9I!t9&I!t90eQ9>eQ6pQ9@Q9F!%>V$2YS9J!u0,!t5<42S9K!sN1S9L!t5&L!vE0eQ9@!t5%BQ9EQ27Q9J!v0,!t09Q9K!sI1S9M!t'&M!t'3B!t'%DQ3q!t'$GQ9;!s|;H!sB&S9!%JB%9N!v13De!#<D,!xN2g025ES9O!#<9%V!#<9~!#<9XT!s6+64!#<9O!zo=!#<,&9P!}}%3S9!$`g%9Q!v[0!{s39OQ9P!}T-3S9R!s_&R!x30!s_:Y!sZ%S!sZ&S!sZGZ!sZ%T!sZ&T!to1!#9D+S9UeQ9Ueg026KS9V!x@&U!x@~!x@ZS!x@,@!x@PS!x@+S!x@+S!#7D-S!#AS-9WQ!#9#13XQ9=O!#9X3!x>&Q1V!sB6Y!s=9Z!sp%!#9f+S9XO2S9YeS9ZQ9YQ6pg03C`S9[!$Yx%UQ9PQ7Mg028_S9\Q2vg03DiS9]Q!%;I$2FO3S9^Q3;O4S9_O4S9`Q1DQ!sh3Q!sc$Q9]!%;_%1LQ1bO1S9aO3S9b!sf&cO4S9d!y6$Q!%6G/!$|O,!s9%F!$_8%S9e!#3i%3Q!$A>$9e!#M'C!$>9+Q!#O<[6FQ6GQ6HQ!$j#'!#M8T!$=AJ!%%U2FO2O3S9fQ49Q!%$8+!#M&G!tz&89!vk%f!%]&%9g!$m20!#M''!$=2/!#LyC!s+$!$qh'!%#h1!#3&'!%#Q$9PQ5EO2S9h!%Lt&!t`$Q9h!xL,O2eg03F0S9iQ9PQ9^O2eQ2vp-0g03G6S9j!yn'_O3g03GSS9k!z7-g03HXS9l!sL-S9mO4Q!sv&mO2!%Lx,101eQ9`!#:f$d!#Sm%!u%%3jO!'$e2Q9a!tt&!#S@s!$Gd-!#mRD9f!xpX1!#7X&g!xf:!#yS1M!|9~!|9FV!|9X9a!$GI'!|6YX!|6+!x]+!vK8!#y|1O!|8R!|&6!}M$n!~K%!|&+n!tU,O2e!{,'b!{}+Q!{x,cO3Q!{s0Q!{n,cO3S9o!{n,o!{n6d!#B_&g027US9p!sq/!#OJ$!st$O2S9qQ9_Q36Q9qQ9cQ38Q9qO1S9r!#9Z$sO4S9teS9uQ9tg029fS9vp,2fxQ1`g02;3S9wQ4sQ36Q2vQ3;!s/-8Q2v!#<W$S9xQ36Q1>Q7KO1g03I5S9yQ5F!#=/$!s>&Q9yQ5IO1Q38!s9'!se'zQ7NQ98Q9sp+01WQ!#?C~!#?CQU!s6+6D!#?C@S9{Q4f!#?D+!s`$@!s0+?!s0'!#?D'!$]4$4S9|Q4hQ2s!%[m%VQ2ug02=HS9}Q4mQ2~O1S9~Q36Q7KQ4o!#?C$!s4,!$@v%1S:0!s<&7@!sE-ZO1S:!sV/[O1S:2!s7-\O1S:3!s7-]O1S:4!s7-^O1S:5!s7&5E!s@,4pO1S:6!s@'B!s/'L!sI-s!t|/4t!s40u!s40v!s40w!s40x!s40y!s40z!s4+7!tP'7C!s/'D!s/'!u,+n!s8'F!s/'G!ss,53!t%/54!s405!s406!s407O!{@$!{=$3!s$IS:7!sA=8Q38g02>RS:9O1Q3WQ5HO1S::Q!#Dj$!#ZH'!#Z7'!#Y~'!#Ym'!#Y\'!#YK'!#Y:'!#Y%'!#Xp'!#X_'96Q!#Fg4!$Zg$7!$^j$:;!#Ft<!sB8Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=84p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!y>952!s=93!s=94!s=95!s=96!s=97!s=%!#`x:!s$cS:<Q36Q9\Q9^!s/'bQ38Q9\!#;D%:=Q38!#=J%9\O2O1S:>!sH'Q36Q7J!s%'K!#f7$:?Q5vO2S:@Q7KO2S:AQ7MQ!s4$!s/$?Q5vQ7M!sV%!#O<$O4!%;x%I!uy%!sYBEQ1!sY$_O4Q5!s0$8Q:AO1S:B!u&%CO9S:DQ6nQ4DQ7Jg02?YS:EQ3z!%+i$2S:F!t#$!s9+Q!sU$O4S:GO2Q1WQ:Fg02@cS:HQ1`Q!#?M$4EQ9xQ9zg02AeS:IQ2s!#>Y$g02C2S:JQ27Q9{O2Q9sO5S:KQ!%-&&8Q:GO3dQ4Fg02CRS:LQ16f0O1Q16f1O!%pE'6f2O1f1f0!%`C+2D0S:Mf3f2O2Q!s/$!%0t$:N!#D~$!sN%Q:M!'6S$!s/%0O2!sh%16f3O1!sA$!%pp%S:OQ:N!sB&4O1!t$$!sB&g02DZf2!tO%f0n20!#Cc&12!s-%0i2J2b!#S?$Ji2K2b!%5f$K!s+$AS:PQ!uR4:OpB112J!s+$K!s+$AS:Qf0Q1;Q2tQ1_Q2sO1S:R!%XJ&s!wJ%!uM$!sK%!uO$Q1;Q:RO2O3dO4i2L1HpB212LS:Sf4f3!u/&L!%uF-g02E>S:!%'l&X!#[f~!#[fXV!s6+6>!#[fO!s_$@!s0+?!s0'!#CH'V!#[f-:Ug02FDS:VQ:DO1S:Wf!&4m&!'>'%Q!'=~$2GIS:Xg02HRQ7Ng02I[O2S:YQ:WO2O2Q3;O3S:Z!%$b%!%wl'Zf!|e$[O3S:\!#LX,0!wK%J_S:]!#J#%WQ:UQ:DO4!%z'4X!#E<%W!%z'$:^!%z',!%%r$!u>$KdS:_!u>&`O2O1g02LgS:aQ:U!se$g02MoS:b!sJ&cO3!%zD%!#at$!zk$!&#R2!y;+Y!y;~!y;ZW!y;,c!y;PW!y;+W!y;+W!y;/W!y;0dQ!y-0!xU5[!#4+&e!xR2Q!xM+XQ:d!xM:Y!xM&X!xM&f!xM5dQ!x@%Q:aQ:d!sv&!x-9!&$f@Z!t:&Y!t:&g!t:-30!s@,O!&$H?X!#Om$!&$H8\!&$H9:h!yy,S:if0!yx3[!yx~!yxZY!s6,!%#`&!'':$!z+OY!z++Y!z++Y!z+/Y!z+0j!z+C]!#3[$kO3S:l!z/<ZQ:j!z/:[!xs&!',2$S:m!z/5j!z//j!sv&!z/3!x+0\!x+~!x+ZZ!x+5Z!x+TZ!x++Z!x++Z!x+/Z!x+0nQ:Wf1!x+51X!#@2$S:o!x5&^!s5%pO3S:q!x5<[Q:n!x5:\!x5&[!x5&r!x5+!%<+&:n!x5/n!sv&!x51!#36@^!t2&]!t2&s!#363]!#36E\!#36>`!u~%t!#396u!#39-vf0!z,,^!z,~!z,Z\!z,5\!z,T\!z,+\!z,+\!z,/\!z,0wQ:Wf3!z,86!vv%x!w,&!'3Y%S:y!z&<^!vz&_!vz~!vzZ]!vz5]!vzT]!vz+]!vz+]!vz/]!vz0z!}-:_!{z&!'8-$S:{!{z+4!}-'z!}-/z!sS%!}-3!wx5!&M2$:|!wx&b!wx'}!wx<_!wx&`!wx~!wxZ^!wx5^!wxT^!wx+^!wx+^!wx/^!wx0~!wx:`!wx&_!wx%;0!wx+5!wx'~!wx/~!sS%!wx0!#5~@b!t0&a!t0&1!#5~3a!#5~E`!#5~>d!y4$;!#B96;3!#5~,;4f0!yp39!sb%5Q;2O3S;6!yg<b!yg&c!yg~!ygZa!yg5a!ygTa!yg+a!yg+a!yg/a!yg/;7!yg:c!x]&!'@&$S;8!x]+8!yg&;7!yg-;7!sS%!yg1!w>/c!w>&d!w>~!w>Zb!w>5b!w>Tb!w>+b!w>+b!w>/b!w>09!w>:d!w>&c!w>&:!w>+9!w>'9!w>/9!sS%!w>-!}}Af!t-&e!t-&;!}}4e!}}Fd!}}?h!#M59;<!}z,f0!y0,e!y0&f!y0~!y0Zd!y05d!y0Td!y0+d!y0+d!y0/d!y00=!y0:g!x$&f!x$&>!x$+<!y0&!ve%g!ve~!veZe!ve5e!veTe!ve+e!ve+e!ve/e!ve0?!|4/!sS$f!|41!v~3h!v~&!'H[$S;@!v~+=Q1_!#{7$;A!sH,O3S;B!&%]+!su$!s[3!w[+h!w[~!w[Zf!w[5f!w[Tf!w[+f!w[+f!w[/f!w[0CQ9~!w[+C!vj%38Q:9O1O3S;D!wc<i!wc&h!wc&E!w-+>Q!w[%!s@%!#3}&ef0O1Q;BQ:PQ!#hA&30Q;A!#h9&~!#h9130!#h9';A!#h9%!#h4%;F!#?M&YQ1;Q2~Q1\Q1]!s2%!+D9$;GQ;AO3S;HQ5VQ1<Q;AQ1<!u=5k!u=&j!u=&I!u=+@f0!s?,O3i2M1b!yq$MS;Jf1Q30f0O6!sx5j!sx&i!sx&K!sx+?!#7v%!s@%O3g02P4S;L!#8k=l!ss&!'JF$S;M!#8k3k!#8kE!+,&$;N!#8n:!'Ji9S;O!#8n&f@Q6p!|a'!vB-!tS&j!tS-!+%;3@O4S;P!th,1Xf@!%t4$;Q!tr,i!#:_$S;R!tr01XfB!#Dw$S!t{&m!t{5S;TO2S;UO2S;Vf0Q6pQ;PQ;Ug02PNS;W!t_1!vT$f@Q3:p+01ff8Q4FO9!s[$RQ;T!yF&!t;%k!tw$!s6$WQ1<f0Q;NO!%$g$Mp+01cQ;Qf8Q32!{+$vQ35Q32Q3:!#]C$O6!uB%f:f1g02SCS;Xf1Q3:Q3:Q4Ff0O5O2i2N2Hr!sy$N!s+$0O4O4S;YO4O4i2O3Hms!{^$O!{d%i2P4__rc!s4$P!sX$Oi2Q4Hinv!s4$Q!&K^$n211100001012!#sC%!sF$Li2R3Hf!tA%R!sSES2H!+'~$S!sRC!yB&!sL&0!sL-122000i2T1!&%&$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!uy%Xi2Y4Hsc!&p]$Yi2Z3Hs!v$%Z!#BD5!&iy/3!&i[0!&hc-e!sbC!&j]&Q4EO!&j^D!t%0i2[2A!v>%!&91$3JQ4_O1!&8b,!&bA%!&%R,!&aR,4EQ5KQ!&a3/;Z!#zm'3S;[O3S;\O3S;]Q!&]$1;\Q!&DV1;[Q!&:,-!sp,!$CA<BQ6E!$CG52!%9m38ZQ6NQ27Q6OQ6MO3!%9O%S;^!sP&;^Q!%9['!%9]-!&5yBg03J;S;_!$C{76YO6!%5IB!&4iD!&3X,!t6;ZO6!%4qL!s+$!&3a,6_g03J_S;`!#4f$Q6`Q6aQ6bQ!s8'!s+8!$E6&!%Dw%Q!&2PN!s+$FQ3JQ6fO1!&2#2;ZO4eQ!&1o+Q!&1j9;]O3O4S;aeQ;aQ!&1e$!&1U';ZQ6mO3S;b!&1+5;bO4S;ceQ;cQ!%wn$!$i:$!$Vf$9uQ9tQ!$D3+Q!$D-74EQ!$D-'S;dO3S;eQ!$CM3!$AG$!$@m5Q!$@h%|O1S;fQ:8!#@i&Q::Q:<Q:=Q!$/i,:CO9S;gQ;bQ4DQ!$,n3!s@$O4S;h!$,n&Q!$,i1!tj%!$,C/;h!$,C$Q!$%O<Q:TQ:UQ:VQ;gO1S;i!#~M7Q:XQ:YQ;i!#~9+;jQ!#}w3Q!#}r0;g!#K~'!#}X7Q:_!tD&k!#\w'!#}N$Q:b!s@&l!#}II:dQ!u20;jQ!#z:B!tm/!#yx7!te-!#yx%!t]:!#7g5!#y^/2}p!#y^-!#xf-!#xc-:j!u:5!#uEA!u:/!#u'7!u:-!#u'%!u:4!tL'nQ;i!#r#,;jQ!#q\B!tL/!#qB7!tL-!#qB%!tL2!vX7s!vX4!#q$'!#p,-!#p&$:wQ;i!#l~,;jQ!#l^?:z!u+0!#i@7!u+-!#i@%!u+3!t:,!#hx>:~!t:/!#eZ8!t:-!#eZ%!t:0!v>6!#e@/!v>%!#e@'!#dE-!#dB$;jQ!#d'?;7!tr0!#`e7!tr,!#`e&!tr1!#`e0;9!sx0!#]G7!sx-!#]G%!sx-!uj7;!uj4!#],'!#\5<;=!tX0!#Xo4;?!tX/!#Uk%!tX0!s`%!#UQ2|O1S;mp!#UQ/n!#UQD;CQ;f!t=$!#R82!#Qv0!t$$!#Qv7n!#Qv-2}Q;m!#Qv&|!$;12}!#Qv+m!#Qv/!#Qs0|!#Qs,|!#Qs%oQ;mO3!#Qp&mQ;Jf1Q2}!#Q#,!#Pe/!wV%!#Pe&Q!#P`4!#PF/!sT%!#PF'!#OKE!sX%!#OK';Vf0Q!#Kf$!uG$!#K_%!s+$!#KW%!s+$Q!#JNGR!sLH!#KBc!tl$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!#JgC!v+%!#Jga3;!#JgR!s/$[f0O1n10212M12001021112T1112A!u5$M!s+$0!tW7!';i6Q4EQ!';HG!':P-ei2\2Ll!s5$\!$DO$!'=S,JO1O2!#K&&!#EK&L!#_]%M!#_]~!#_]XK!s6+4M!#_QOK!#_Q'K!#_Q'K!#_Q-K!#_Q/pO3S;q!#O:%4lQ4nQ5BO4S;r!#NCC2!%qys5R!%qy9!s[@S!%~-/!#LyB!w%$EQ4Sf0!$~D$2bf1O!$j\/f!'0u&PO1f5O!'0uCJQ5TQ;pQ4n!&WW$;p!&Gg$!&eQ-LQ;pQ;rO4eQ!&WJ$;qO2!#LP-!sG$!#L0%r!#SQ-sO4S;teQ;tQ!&W?1M!z}&N!z}~!z}ZL!z},V!z}PL!z}+L!z}+L!z}/L!z}0uO3Q;s!#OO0MQ;uQ!vU%veQ;vQ!&YP1O!&YP$;w!&YP=O!&YP$;x!&YP$;y!sG6OO2S;z!&YP$;{!sG6VO2S;|!&YP$;}!sG6YO2S;~!&YP$<0!sG6]O2S<1!&YP$<2!sG6`O2S<3!&YP$<4!sG6eO2S<5!&YP$<6!sG6lO2S<7!&YP$<8!sG532O2S<9!#dB+!+W7%S<:!%9@$<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2!&YE$;yQ<B!&YE$;{Q<A!&YE$;}Q<@!&YE$<0Q<?!&YE$<2Q<>!&YE$<4Q<=!&YE$<6Q<<fZ!s1$8Q<;fY!s1$:!&YP%G!&YPC!xf$!#q%+O!|K~!|KZM!|K,[!|KPM!|K+M!|K+M!|K/M!|K/<C!&Y>5;!&Wo&<CQ!&Y64;z!sD-!&Xy3;|!sD-!&Xq3;~!sD-!&Xi3<1!sD-!td4<3!sD,!&Xa4<5!sb-!&XQ3<7!sD-!&XD3<9!sD,!&XDB<DeQ<DeQ7IQ<C!yR%7NO3S<EeQ<EQ6pQ!&Qx$!&QW$!&Q&$!&Pf$!&PJ$!&P-$!&Oi$!&O,$!&NI7NO1O2S<FQ!&NI'N!&NI&<GO2S<H!s[04^O2S<IQ1JQ4^Q7!}I$JO2S<K!}V&LO2S<MO2S<NO2S<OO2S<PO2S<QO2S<RO2S<SO2S<T!&N2E!%3r5!%}4[Q88Q!&GL1!%{+JXQ<T!s/$!&GL>Q8=Q!&Cz2L!t{]@Q!&@r2L!t|J[Q<S!s/$!&@r>Q8BQ!&>D6!%}%[!&3-+!&7@=E!t1%!&'dH]Q<RQ!&7@'!&4Pa!tH$I!&4PK<QQ!&4P'!&3Y<Q8SQ!&-PCDp+01H!&-PK<PQ!&-PK!%3b1G!x&]WQ!&+46G!z0JcQ<OQ!&+4[F!u,]^Q!%y[CAp+01Bp+01C!t;%:!uIHgQ<N!s/$!%y[>Q8aQ!%w,7E!uI]cQ!%sn7E!wQJkQ<M!s/$!%sn>Q8eQ!%q;7D!u-]!%ke%!%m|2D!u-I<HQ<L!s/$FQ<G!yYD1!%m|&S!%m|0S!tC%N!u=d!#;g-S!%m|,!t/K!uL&K!%A5%<IQ<J!uLEJQ6@Q1OO2Q6@p!&_9^Q8iQ!%kN-@!syM!%kNIQ!%kI'P!#FP~!#FPXN!#FP+^!#FPON!#FP'N!#FP'N!#FP-N!#FP/U!%kI$<!z?$JQ<V!%h[9<U!%kI$<W!sO&W!sO>:O2S<X!sO&X!sO>;O2S<Y!sO&Y!sO><O2S<Z!sO&Z!sO>=O2S<[!sO&[!sO>>O2S<\!sO&\!sO>?O2S<]!sO&]!%kI9<U!%kI$<^!sO&^!%jx9<U!%kI$<_!sO&_!sO>HO2S<`!sO&`!%kIC<aeQ<aeQ8yQ<UQ9!xF$beQ<bQ!%gW:!'L3:60!%gH&<c!tM&c!%dD0<dQ1D!s{U!%g@,<e!t$&e!%fC0<f!t$X!%g@$<!'Wo%<g!s{2h!s{X!%g@$<i!s{&i!uz2j!#JN%kO2S<lO2Q!%cu$!s~+!%c|<!sI0S<!%uW%<m!%d'1<deQ6pQ<fQ<lQ!%f#%@!t'BK!sI1S<!%v3%<n!%f#1<f!t'%hQ<kQ!%g+-P!%g+D!t'+!%vg%<o!t'3h!t'%j!%g++60!v-=!sB%S<!%w5%<p!v#3j!%g+=Q9OQ61!%d;&<!%wP%<q!%d;B61!%d;/<!%w`%<r!%c_B61!%d;&<!%wk%<s!sZG!%d;$<!%wv%<t!%d;;<ueQ<ueQ9VQ4iQ9XO2S<veQ<vQ1\Q!%N?'QQ61Q9rO4S<weQ<w!$0V4;d!$05,rp+01SQ7=Q4fQ7>!$05/R!$05%!%Io9!%Ib4!%IZ'!%IR'!%IJ'!%IB'!%I:4!%I244oQ4rO1Q!%Er<!$1c1!$1]'!$1h,BO9S<xQ;s!$1h7!s@$O4S<yO!$1h:!vE$!%8N,Q!%8I$7=O2Q9rO5!$2%,<y!$2%G8lQ:VQ<xO1S<z!$2%><zO!$2%'<{!#YZ%!$Ha'V!$Fd4Q!#~d-SQ8lQ<x!$W=6T!xI&SQ2!+QQ0!#Z\$8lQ:_!to&|!#}Q&8l!sX%:b!s@&}!$2TI9WQ!u]0!u@5W!u@B!sj%!u@8U!u@&T!u@99WQ!u8,9W!sP%!u0:!$_j@V!t7&U!t73!$Dc$U!#vC&!$Mz=T!$_g>Xf!+T2D!vq+!#Eq$W!#Eq%9{!#Cn$9|!#C?%~!w7CY!w7BVQ<~!w7:W!$<',!w76<~!w7-<~!ss&}!$4|9UQ<z!$4|,!tw+:oQ:[!tn>W!sa$x!$:X6!$5/'U!tW-!$:P&!tW2Q:i!$}S-Z!#Ia~!#IaXX!s6,!$[6&X!$[6SX!#@T'X!#@T'X!#Im-X!#Im,Q<z!$7P,!wX,xQ:k!wX>ZQ:j!wX0!$;/+!$7['j!wX/!$;/%!wX3!tE3|Q:p!tE>[Q:n!tE0!$;$+!$7f'n!tE/!$;$%!tE0Q:v!$7-$!tE+;5Q!%+$2Q!$:A3!tE/!$:A+!$79&:z!tE/!$:A%!tE1!$:#3!sx-!$:#,!#jr&:!|i/!$:#&!sx-Q;4!$6Y-a!{<&b!{<~!{<Z`!{<5`!{<T`!{<+`!{<+`!{</`!{<0x!$<-6!$9Z'7!vy-!$<-&!vy/!s`&!$;n+=!$cH%!$rQ$O3S=0!$9R2!sS/!t5&9!$dy-!$<C%!$dy'!t:1!#6q,e!#6q%d!#6q0!$ds&!s=%O!$9{/=0Q;FQ!$c`7!$<Q,!$cF%f!sg+012M!$c>2!$=m,?!$st2!$9=5@!#;a3g!#;aEfO1O1S=!#;d;!,5HA!$:5/!uV-!tP&f!tP-!$bE-!$b;-!$nG$3S=2!tP0!$b2'i!$b25=3O2S=4O2!$b/'=4Q!$b&6gf@Q3!x^$b!$b&,=2Q=3!$b&/g!$b&3=1O!$b&,_!$b&89!#J;%!$b&,Q!$a}$9!$a}-!sn$!$aw,O!$=4~!$=4~!$=4UU!zU4!$:U8!$;[K3;!$;[W]2Lg!s5$]f0O1n200212M!ua%2!uj$!s'$i2^2b!ui%^!s+$M!#Et@J!#3%%I!#3%0!+sr6HO!+sr8HO1O!+srDI!~'FH!#Ff>L!#FfBei2_3Hsw!um$_i2`2Z!+XK$`i2a2C!v3%a!s+%i2b2_H!s`$bi2c2H!+l2$c!z&?!$j?$d3KI!{W%di2e3Kh!+@b$ei2f3Kw!s3%f!zK+0!zq9i2g3Kw!$jD$g!sSEh3Ki!+9B$h!sSEi3Kh!$Au$i!sSEj3Kp!sS%j!sSEk3Kw!sS%k!||7!sS'!vF%l3P26!sS$li2m3P25!s3$m!w$+!t5<n3P2!&qH$n!~YCi2o3P2!#5>$o!tb?!sS%p3P2!yE%p!sSEq3P2!%c=$q!sSEr3P2!s3%r!u&Es2P!tT%s!t#Et2P!$fu$t!sR=i2u3HL'!w@$u!~M=!,}l%;Q2s!$O},sO2dO3Q1<efD!~bAfC!~_6fC!~\1;oQ1<eQ;GQ1<e!&'|0fD!~a:!,yp$^O!-#4$!t6$!~e'!#X$,!,yM-37!u8'5Q37!u8%39O3!#XB%!#3A-fG!#3>Ev4Lil!zy%vi2w4Lai!s4%wi2x4Ln!s4&xi2y3Lh!$s6$yi2z3Lw!s3%zi2{3LIN!s3${i2|5Lstrm!s5$|i2}3LHD!s3$}i2~3LP!#9y$~i302LWpB2130i312LS!s2$1i323Lsp!s3$2i333H1!y$$33i345Hlook!s5$4i353Hai!s3$5i362HL!s2$6i372HK!s2$7i383HRI!s3$8i391s!s1$9!uw$@i3:4reg!s:%:o").
Qed.

End Walk.
End FXG.
