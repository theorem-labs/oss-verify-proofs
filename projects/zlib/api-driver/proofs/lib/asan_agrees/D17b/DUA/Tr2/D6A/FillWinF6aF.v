(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aF.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aF. *)
(*                            's D6A/FillWinF6aF replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the end: high_water (f + 0x8ec: zero
   the window past the data, WIN_INIT bytes or up to its end, by at most one __asan_memset call; the twin of
   FillWin6uD.exit_run with its xfin / xmem pieces) and the epilogue (f + 0x9e4; the twin of FillWin6uD.epi_run). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aF () := KReplay.lz_vm "#%DQC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A:FillWin6aA2RI!u$g!sw&Model5fw_wf00C!v$r9ds_w_size!t$s<ds_hash!t'%!w#q4CSTL!szr6LREGSAC56Stdlib6ZArith6BinInt1Z2l!vAt>ds_windo!wHy=ds_high_waterC9!t+T2E1!v?'Mem5fp_sp!w<g6Segs6a8s6a_segs!#4_=Z02!xVsFW_STK!#3{15Logic3and00!xq<3pow!ved4fp_S!uh@1!tO=add!tOY8DSLayout8dsl_SIZE!u?hW!|=>t!txcp!|'&!v,=mul!{=hPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zvk5fp_IN!t]b5zp_in!#7Xe6ZIface7arr_lenI!~w?!#><s8cs_input!t#s7ds!xc%!#A=q6wf_ws!#:jhwf!tlwhsr!s}s5wf_ni!wis:cs_next!{,i!u#4a!u#t;cs_avail!u$v8wf_inle!v%xws!#?S72eq!~0i!t>4l!#JDw!#<z$!~/xz!u}wpl!#5+vprev!z<wwmask!w~x_!t$$!#Az;sub!wDwhs!s|x!xBxhead!xBwh!xBw!#S^'!t'k!u+/9!x$$hif!#>Ps=!#Ue'!t+k!#3M2ins!|Nwinser!v,t;!#AW$star!v't7wf_loo!z8xlooka!|>w5wf_sl!s|wm!y,t>ds_match_!x-x5wf_ih!u's8!{2%_h!#7>ww!s|wt!#Drwtota!#Drv7wf_wrap!u&s7ds!s~k!#P{%3arr!#Ei9x00I!#MsT4LibA5ExecF7mstepsF00C8!t~UPropExec4mkstK!#mQC!#nf,!u<-4True01!#c0m7s6a_rom!uI`get!#QoZSymEx2Expr2zw!#ar?3!#p[;4bool00!tPY9!tP%Tac6reg_in!v{g;!|L&F6aC3fwkK!u1A!#g/r9am_bounds!#qcU!t#&6U!sw+uA6ub_pre!#gg=6modulo!#nxwC!#IY<di!#bxd3zst!#q|rFWSA!szr3FWL!ubY6MemRel6mapped!sj`9!s7$_ou!vPs2LFC!#nv7notK!#|4B!|Ns5slots!s{r8fl_list1!s~z2!xG`4cell!w/<3nat!$%L-!sE71I!#:P<!$#mr6SHW_RI!|psSHW!syg8RtCellsA9rt_c!s0$!s}c5AUB218Ck6aStmt<ck_tabs_shz0C;!t&a7ShadowA4!sso3shz!src6StackA8stk!u_%!x]gDeflKitA6a4rw!#>+h!#8G0AM!vbd!#q?$A8amem_rng!swk:HIGHMEM_LO!#uPa>dsl!$&`-!~Y75proj1!t7b;dsl_scalars!sqg!#fj$A!sqb9dsl_prev!sohheadA!#w\a;z!vFd!sq'9zsl!#v:%!uSa?!w7,!$1|$!sua<!xy$!#\H&!sra=dsl!#[8,!ssa:!u^,!#Ecc9apart_get!sqd:fw_regions!#KF<prod01!t:d8fp_!u0$C4!#Hy%9micromega;ZifyClasses;rew_iff_rev!#3;2Peano2l!siC5mkrelI!#?r?!#Kn=of_nat!sF34Znat5Nat2Z6inj_ltK!#u/:1!vk=list01I!u65:ZM!uA,!t?$!w'$!$Cg=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#UbA1!sxA=!sx0C!xo<4findC!#MO;lengthI!~uA0!~ud5!~r&!t5'5Lists7ListDef3nth!#B^rhide!#a78or!#KMthidde!#[xrK9fwf_fact!#=`V!#c7,3!#Dif!#IF%9s!s-$_of!udg9CalleeF6a<win_shad_rngK!y?:6Forall02I!zOX6!#`q$8sidecon!{?\!sn+c_deno!#=8Y!#bO+3mkE!}Y<3app!#9`A2!tOc6NoVals!~Ed3fam!v'dF0'K!xMi5!snY!#hZ,4expr0:!snj3!snj2!snj1!w-j1K!$_a?5Instr;branch_!sX$2!sXT6!#3ug!#4s$Sym6sh0_rd!#;~59SatDivModCZ_div_nonneg!s,&!#D~;>pow_pos!sNC:pow!sJ'!tKBmod!tK1!#D3?2!#CmE8!sJF5!#AiH3!#B[D!t`G!smF!sIF7!#td^3rdnC!|_c2ed!#hlC1!$hp:?!s<26BvBase=bytes_le_to_Z!#6Vb=symex_read_le!#ZG78eq_ind_r!z|<9mod_small!sI<7div_mod!sG<=mod!|8$boun!sMBneg!sM25!xn$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#Fl;:comparison!#PH=7!sL%e!#QUA9and_morph!sOB6eq_iff!wX9!#S%$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#T#Dapp!}L6!#R<:2!#3YC5Psatz06!sOK!sxL4!#3C=3Pol!#P0E!sp&5!sOK7!v8N1!sRN!#5^6!#8M+3!#6kE7!#8%H!#S^E5!#Mq75False!#U97!sf24!#IXB1!#Hh_9scs!#Hih=!t^%_of_rev!#[R73an!#^x[!t7,7pins_okI!#Cah0!#:pdvv!uJc8vb_goal!$?Df;Lmatch!$JW%b_range!s~r2wb!txsp!txzpb!xOd3vf!ztd8f!xP'!{ecrg!so$!#U/_6!#i\$00K!slg1!#6PE6!#4U_7flat_ok!#UR<snd!t0`6sok!t/@fs!#5yc8!x%&!#];a6acc_inC>!skU!#_&=F3FXG4Walk6shAccS!tsa<rng_acc_lit!#H`Y7!vW%F7accs_ok!sla8run_acc!$3kr4fwCA!y0c;entry!%2`$!u]a<symexF!#jW%!{x_9sym!%4B%1!#3s`s!uT$!$J'W!t]8!#bk`3ru!$up>N00C!$JJ?;bv_unsigned!sPA5bv_eq!#5O`reg!{b]!wG+_reg!#9pdchang!$@]Z!sn-sr_pins!uJ`5sr_i!#8Aainv!vyc4s_pc!sh`9mem!#HP^!v-+_log!zNA4BvWf!#}<9x!#Hgd:!$O4$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMSET : asan_memset_run6aFk.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).
Local Abbreviation RI_updW := (FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water :=
  (FillWin6aA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation win_tight := (FillWinF6aR.win_tight mem S sp p zp ds HFW HD2 PV2 HAM).
Local Abbreviation RI_callee := (FillWinF6aR.RI_callee mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HAM HLFimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold mapped, FW_STK, dsl_SIZE, zsl_SIZE in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold FillWin6aA.fl_list1, FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
  Z.div_mod_to_equations; lia.

(* a side goal of a walk, without fwa_lia's per-disjunction retries *)
Local Ltac hw_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(** * __asan_memset(window + off, 0, n): the window zeroed in [off, off + n) *)

(*                   (proof only): the runs' two costly hook goal shapes (      z73): the state's shadow bytes are
   accessible (proved once, by fwf_hook itself, for any offset) and read 0 (the shz0 fact that starts at S tried
   first); every other hook goal goes to the file's own hooks *)
Lemma shAccS : forall c, 0 <= c < 5968 -> acc_in RNG (zw ((S + c) / 2 ^ 3 + 2147450880), 1%nat).
Proof. intros c Hc. fwf_open HF HFW. fwf_hook. Qed.
Local Ltac fwf_hook_fast :=
  lazymatch goal with
  | |- acc_in RNG (zw ((S + ?c) / 2 ^ 3 + 2147450880), 1%nat) => apply (shAccS c); lia
  | _ => fwf_hook
  end.
Local Ltac sh_rd_fast :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw ((S + ?c) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with H : shz0 segs m S ?len |- _ => apply (sh0_rd segs m S len (S + c) H); lia end
            | sh_rd ]
  | _ => sh_rd
  end.
Local Ltac symex_read_hook ::= sh_rd_fast.
Local Ltac symexF_acc_hook0 ::= fwf_hook_fast.

Lemma hw_memsetA : forall regs m s off n (raw : Z),
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m ->
  getr regs 1 = zw raw -> getr regs 2 = zw (sp + -320) -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw n -> 0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memset) : word) m s6a_rom) (mkst R (zw raw) m' s6a_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ FWX m'
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s off n raw HRI HW HK HX H1 H2 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM). unfold mapped, FW_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & _ & SSK & WW & _). unfold FW_STK in SSK.
  destruct Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat.
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (AMEMSET RNG m regs (W + off) 0 n (zw raw) (sp - 320)
              ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MW; lia)
              ltac:(intros Hp; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]
                      | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) ltac:(unfold AM_STK; exact HSW)
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia)
              ltac:(apply ret_ok_zw; [lia | exact Hraw2])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite H2; f_equal; lia) H10 H11 H12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hp; eapply fwf_wsr_sub; [exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hfill & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memset) with ((waddr! AddrA.f___asan_memset) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  (* the window's part of the call, on its own: mw *)
  set (mw := wbytes m (zw (W + off)) (repeat (ms_bb 0) (Z.to_nat n))).
  assert (AGW : agree_out [(W + off, n)] m mw).
  { subst mw. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite repeat_length; lia |].
    rewrite repeat_length, Z2Nat.id by lia. apply sub_franges_here; lia. }
  assert (Hso : same_outside m mw (W + off) (W + off + n)).
  { intros x Hx. subst mw. rewrite wbytes_const_lookup by lia.
    destruct ((W + off <=? bv_unsigned x) && (bv_unsigned x <? W + off + Z.of_nat (Z.to_nat n))) eqn:E; [|reflexivity].
    apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. apply Hx. lia. }
  assert (Hfw : filled mw (W + off) (W + off + n) (ms_bb 0)) by (subst mw; apply filled_wbytes_new'; lia).
  assert (Hagw : agree_out (stk_out (sp - 320) AM_STK) mw m').
  { intros x Hx. subst mw. rewrite wbytes_const_lookup by lia.
    destruct ((W + off <=? bv_unsigned x) && (bv_unsigned x <? W + off + Z.of_nat (Z.to_nat n))) eqn:E.
    - apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Hfill. lia.
    - apply Hag. cbn [in_franges]. intros [Hin|Hin]; [| exact (Hx Hin)].
      apply Bool.andb_false_iff in E as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  assert (HRIW : RI mw (set_window s w')).
  { eapply (RI_updW m mw s w' off (off + n) HRI HK).
    - replace (off + n - off) with n by lia. exact AGW.
    - intros x Hx. subst mw. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 s6a_segs m mw W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfw Hso
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i),
        (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; lia. }
  assert (HKW : CSTL (set_window s w')) by (apply FillWin6aA.CSTL_set_window; [exact HK | exact Hl']).
  assert (HXW : FWX mw).
  { subst mw. apply FWX_write_other; [exact HX | lia | rewrite repeat_length; lia | rewrite repeat_length; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs mw (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. pose proof HAM as (_ & AMW & _). unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  pose proof (win_tight mw m' (sp - 320) 4096 ltac:(unfold AM_STK in Hagw; exact Hagw) HSW0
                ltac:(unfold AM_STK in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  destruct (RI_callee mw m' (set_window s w') HRIW HKW HXW Hag'
              (FillWinF6aR.grows_win sp m mw m' Hag' HGR' ltac:(intros x Hx; apply MF; lia)))
    as (HRI' & HX').
  split; [exact HRI'|]. split; [exact HKW|]. split; [exact HX'|]. exact Hfr.
Qed.

(** * high_water's walks (the registers at f + 0x8ec are LREGSA's) *)

(* the reads up to high_water >= window_size: high_water's shadow, window_size's (through its frame slot), the slot
   S + 104, window_size, high_water *)
Definition HWR0 : list (option expr) :=
  [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 104)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EVar 32) (ELit 104)); RVal (EVar 41); RVal (EVar 42)].
(* then strstart's shadow (through its slot), lookahead's shadow, strstart, the slot S + 180, lookahead *)
Definition HWR1 : list (option expr) :=
  HWR0 ++ [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
           RVal (EVar 43); RVal (EAdd (EVar 32) (ELit 180)); RVal (EVar 44)].
(* then the window field's shadow, the slot S + 96, the window *)
Definition HWR2 : list (option expr) :=
  HWR1 ++ [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 96)); RVal (EVar 34)].

(*                   (2) (proof only): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six
   side assertions are left open (first branch idtac) and closed by their own sentences `6: fo_acc. 5: fo_sok.
   4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.` (the branch tactics word for word); method after             *)
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac run_hw s dirs rds :=
  let pins := eval vm_compute in LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 64); (43%nat, 65537);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_window_size s; ds_high_water s; ds_strstart s; ds_lookahead s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_hw HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C5944 := fresh "C5944" in let C104 := fresh "C104" in let C172 := fresh "C172" in
    let C180 := fresh "C180" in let C96 := fresh "C96" in
    cellS Hz dsl_high_water C5944; cellS Hz dsl_window_size C104; cellS Hz dsl_strstart C172;
    cellS Hz dsl_lookahead C180; cellS Hz dsl_window C96;
    unfold cell in C5944, C104, C172, C180, C96
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

(** high_water >= window_size: nothing to zero *)
Lemma hw_doneA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> ds_window_size s <= ds_high_water s ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom)
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aF ()) [] "#6t0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005NS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006`g0088S1C!sQ$O1g009RS1D!s5&f1O3g00:oS1E!s9$f2O2g00<CS1F!t>+f5!sL$=YS1Gg00>5S1Hf4!ss$?TS1If4O1!s]$A2g00B9S1Jg00CMS1K!vG41!s+1!s//!s5+!s8%!vq&LO1S1MO1S1NO1!s$,S1O!s,%P!s</!s9%QQ!tG91Q!sT7RQ!tu<!s/%O!sZ3!s^%Sg00CkS1T!wdB3HFWO<g00EAS1UQ1GQ1T!sO$O2Q1G!s0$g00E\S1V!tX'!uq&W!s6$1!s%1!sB&XO1S1YO1S1ZO1S1[O1S1\O2S1]O2S1^!wU$F9Q1JQ1QQ1RQ1SQ!txJQ!ts$g00G?S1_p,1SO2S1`!s:&]S1ap,!us$H:S1bO2Q1]O!yL%IB!t>Zg00JHS1cQ1_g00JdS1dp,1pO1!vA$Q1aQ!s7'g00KlS1eQ1WQ!{;+O2S1fO2S1g!tZ$S1h!t]$LI!uu]!tX%MPS1i!tX'S1j!t['!s:&Q!tD%k!ux,NV!tAcO]S1l!tA,m!tA'!s:&Q!uq&D!uq-nO2S1o!tS,Pc!tScQlS1p!tS,q!tS'p!wK+S2S1r!xj/T:!tCcUAS1s!sI$!tD%tQ1c!tD$!s;'g00VFS1ug00WXS1vg00X6S1wg00YOS1x!v1'1S1yO2S1zO2S1{!tq,Zg!yI,!v`,!s,$g00\>!u7WS1|O4!u<'!#3M-;O1S1}O1S1~O1S20O1S21!zq02!{B%!t`,!#4442Q20!#3w'23O1S24O1S25O1S26O2S27!uP$]E!uP<Q!to23!sH/O2S28!s@$D!tT1!t0%9O1S2:O2S2;!t5$^\S2<!t8C!x<&`2S2=Q!w[/2>!sk$aMS2?!t}I_g00bcS2@!sn1AO2Q1cQ2AQ1VQ!#5{%:O1S2BO2S2CO2S2D!t9$d?S2E!t~FaQ2>Q!s}%z!s_$eX!s\7fAf?O4g00fnS2FQ1vQ1CfAO!xD/3g00gH!sc8Bf@O4Q!s^&uQ!z}$h^S2GfB!#5>$f!sd$j8!sd8CfA!sd,HfC!#4'$3g00kO!sW8DfB!t=4leS2HfD!t=%!u&0n=!sk8EfC!sk'g00oVS2IfEO1g0110S2J!z{23O1O2O3g011M!su8FfD!tb,DfF!zI03g012c!s^8GfE!uB3149S2KfG!uB%!sk05Q!sk8HfF!uB,16jfHO1Q2J!{a2!u:,8G!sm8IfG!z_019aS2LfI!tW%cQ!s2%Q2B!#3{$1;!{R8fJfH!sm1<VS2MfJ!#;9&!s2%g01>0S2N!s>%!sv$?L!sv8KfI!}3,1@dS2OfKO1!sY$BA!sY8LfJ!{f,NfLO1Q2OfL!zK'2g01CW!s`8MfK!u31DmS2PfM!uz+!s2$Q2C!u&&F!u&9NfL!sm1GbS2QfN!sm+!s2$!sm,I;!sm8OfM!sm-Q1IfO!sh'!s2%!#3,,;O1S2RO2S2SO2O2Q!#4}8fPfN!vl'Q2=Q1xf!#Df$2Q!#4i8fQfO!tR/2@Q1xfQ!#4]$T!uD&T!u@&Q!#4B8fRfP!wV,!tC$RO1O1!ss&R!tO&!{f$Q1w!s:-!v;$J!{\9SfQ!w&1KgQ1xfS!ti%U!ti&UQ!v-%g01MC!sn8TfR!sn1N[S2VfT!zn+!s2$Q1WO2O2fRQ!#Jm&!t0$U!}r/Q2GfV!y{'3!sC4H!sC'!tS'!sJ6K!sJ'D!sJ2g01P3S2W!v>&V!v^$1y!si/2VfVO1Q2V!t,7C!sB$!tI/!#4['V!v,/O3O2!s$'g01QAS2XQ1>!s%$Ug01Q[S2YQ1Jp,3RNGg01RcS2Zp,2fxfZg01SdS2[Q1<!#>2,!#Lk-!#M77!s+/7O1S2\O1S2]!x7%^!#>d+_O!#Kt62`g01TGS2aO3S2bfYg01TcS2cO5Q!th'0Q!tc6!#M'11Q!t/;dQ!t&%efYQ2cO5!yE%2FQ1=g01V6S2f!t0&5Q1W!sS&g!v^$W7S2hQ1a!#Lz%1X;S2i!tI1!s%%4O1S2jO1S2k!tC%lO1S2m!s2%nO2O1S2oO3S2pQ16Q15O1S2q!y-%XYS2rg01Y9S2sf0g01Z@S2t!tN$[TS2uO3S2v!t~%Q2ff2f1O2S2wQ2ff\f1O2O3!#TG$i201rpB1120O2O2i211RpB0121O2f0!{P3X!{P?Y!{PFY!{P9Q!{K+YO!{K8Y!{K>Y!{K;Y!{K;!u36Z!u3FZ!u3CZ!u39Z!u3>Z!u3;Z!u39Q!}Q-Q!}L-!{]+^Q2bf]Q!{q3e!s:&!{-&pQ2qQ!y7,!y-$`!y-/!y%,!x|;Hf\!vRF]!vRC]!vR9]!vR>]!vR;]!vR:!te5^!teC^!te9^!te>^!te;^!te7!x7DbQ2bfa!x76a!x7Cd!x7QKf`!v+Ca!v+9a!v+>a!v+;a!v+8!t?2b!t?9b!t?>b!t?;b!t?5!wCDfQ2bfe!wC6e!wCCh!wCG!u^+d!u^9e!u^>e!u^;e!u^6!s{/f!s{>f!s{;f!s{3!vYDjQ2bfi!vY6i!vYCl!zvJ2Vfh!uB>i!uB;i!uB4!s]/j!s];j!s]1!uwDnQ2bfm!uw6m!uwCp!}oKCfl!t|;m!t|1g01\4!#[BEp,3HD2p,3PV2p,3HAMO:Q1UQ1`Q!#GM%ap,1S!#Zu3!#iw44O1S2xO1S2yO1S2z!#@]${!#B=0|O2S2}!#L9,1Q!sU%~O1S30O2S31O2S32Q!#Lx+!#ds'S33!s='gQ!sN%!#IC$j!s='k!s=&5!s7$m!s='o!s=&6!s7$q!uP+!#aA'!uU4XO1S37!u+&38O1S39O2S3:!sp&;!sj'{!s7&<!s{-a!#^C8!s%e29O1!s$YS3=O1!teU1!s%@[!tFE!s$1S3>!s,%?O2!t[:!yh+!w:$@O1S3A!sm5BO2!#n:%S3C!#n=&!wP&DO2S3E!#9U$S3F!s,%G!s,%H!s,%I!|l$,3HUBg01]MS3J!|3%!|-&O3Q!s82!~[DtQ2bfs!~[6s!~[Cv!~[Ig01^]S3K!}D+!v?$LO2S3MQ1_O3Q1cQ!#oO&!s2%!{E+O2!#3-%3K!{Y,!sb%N!sb%!sE,!#kh'WO2S3O!sE3i!sE0P!tH&tfzQ!#vh,p+01AO3!#PT$_=S3Q!sA0B!#7_+=Q2f!s9$!#Mi&!#fZ%2aO3S3RO2Q2hQ1ag01`SS3S!#4<4!yF$2xO1S3T!y6,UO2S3V!#3m/!#sx%3!u-$XO2S3YQ3?O2S3ZO1S3[!tbA2Q1YO1S3\O1S3]!tm&^!tm'!tb1!sK%_O1S3`O1S3aO2S3bO1S3c!vi&!t07!tT$!#Q4%3e!t$0!#4%$fO1S3g!#@VHp+01DQ2bp+01C!zS5!s=,!zV=p+01F!zYD!xH2D!vd5EQ2gO2Q2o!sA8!uu'2!vR$h!uu&i!uu%3VO1S3j!s_A]O1S3k!s_&l!s_&?O1S3m!s_@11!tC&nO1S3o!sg&p!xA9!#5G$2jO1S3q!y},rO2S3sO1S3t!tsAkO1S3u!t2&v!t2?!{:,zO1S3w!#5P2xO2O1S3y!t>@3qO1S3z!t>&{!t>&WO1S3|!twAyO1S3}!s_&~!tw32lO1S40O2S41O1S42!w$A2Q1MO1S43O1S44!s{%45!s{'Q!~,64!}[%46O1S47O2S48Q!}c$49!}c%4:O1S4;!tFANO1S4<!t>&=!t>$p,1S!#D_-!t}:1Q1LO1S4>O1S4?O1S4@!sm&A!~J:T!u#%BO1S4C!wb$4D!~D2!z31!t&%EO1S4F!t&&G!t&4}O1S4H!su%I!#Wh-O!#R91!t2'FQ3RO2Q!#4u6FQ3^O2Q!#4'3FQ3eO2Q!#3YNH!#3Y%G!#3Y8G!#3YEJ!#3Y@!s>%!#;:%!tx'G!#3I<HQ3iO2Q!#3'6HQ!~m$!~e7HQ!~G$!}l7HQ!}V$!|o7HQ!|Y$!|Q7HQ!|;$!{w7HQ!{Y$!zr7HQ!z\BHQ!z6$!yh4HQ!yJ$!y1II!vA=I!vA=I!vA=I!vA=I!vA=I!vA=I!vA=I!vACI!vA:I!vA=!si3J!|J=J!|J:J!|JUL!|J&K!|J9K!|JFN!|JVK!xl=L!xl=L!xl=L!xl=L!xl=L!xl=L!xl=L!xlCL!xl:L!xlMM!u|=M!u|=M!u|=M!u|=M!u|=M!u|=M!u|CM!u|:M!u|;!sg3N!{h=N!{h:N!{hUP!{h&O!{h9O!{hFR!{hVO!xO=P!xO=P!xO=P!xO=P!xO=P!xO=P!xOCP!xO:P!xOKQ!u_=Q!u_=Q!u_=Q!u_=Q!u_=Q!u_CQ!u_:Q!u_9!se3R!{-=R!{-:R!{-UT!{-&S!{-9S!{-FV!{-VS!x2=T!x2=T!x2=T!x2=T!x2=T!x2CT!x2:T!x2IU!uB=U!uB=U!uB=U!uB=U!uBCU!uB:U!uB7!sc3V!zL=V!zL:V!zLUX!zL&W!zL9W!zLFZ!zLVW!wm=X!wm=X!wm=X!wm=X!wmCX!wm:X!wmGY!t}=Y!t}=Y!t}=Y!t}CY!t}:Y!t}5!sa3Z!yj=Z!yj:Z!yjU\!yj&[!yj9[!yjF^!yjV[!wP=\!wP=\!wP=\!wPC\!wP:\!wPE]!t`=]!t`=]!t`C]!t`:]!t`3!s_3^!y0=^!y0:^!y0U`!y0&_!y09_!y0Fb!y0V_!w3=`!w3=`!w3C`!w3:`!w3Ca!tC=a!tCCa!tC:a!tC1!s]3b!xN=b!xN:b!xNUd!xN&c!xN9c!xNFf!xNVc!vn=d!vnCd!vn:d!vnAe!s~Ce!s~:e!s~/!s[3f!wl=f!wl:f!wlUh!wl&g!wl9g!wlFj!wlVg!vQCh!vQ:h!vQ?i!s[:i!s[,!sY3j!w+=j!w+:j!w+Ul!w+&k!w+9k!w+Fn!w+Vk!v-:l!v-=m!v-=m!v-:m!v-2!s]2n!sx=n!sx:n!sx/!v~F20!v~&o!v~9o!v~E22!#|&G!tp&20!uK<21!uK921!uK0!s[22!s[:2!s[,!u~G4!u~%23!u~8!s=&!u~A6!u~P4!u-:5!u-,!tG%!$vqT!sm$!t2$O;!#~=$a0S4J!$gz-!t~$p!$&;-!s[$O9!sV%b5S4K!t;&!t,/+026!u{$g01cIS4L!tc-2ds!sF0d\S4!tY$6Q2J!$+J$1TO2S4NQ1T!xk%!sF&p,1SQ1b!s:0!$38'!$Kw'!s?+i!s?;!$%l'n!s?2!$3#'r!s?$g01e`S4Og01fg!vu3dsO4S4P!w:&!uG$!ss$1=g01h9S4Q!wu$A!sG%f0O1g01hRS4RQ1@O1S4SO3O1S4TQ!sP++028f1O1Q!sB%!y7%i221x!y<$2!w|,6!$Y:$!s$3!{#G9!{#&8!{#98!{#F;!{#D!y[58!y[47!y[$Q!yV;9!tR%!yQ7!sA'!v%$9Q!y?49!y?69!y?;9!y?;9!y?;9!y?4Q4OQ!xy/9!xy'Q!xM2;!xM4!xH39!xH:!vH>:!vH=:!vH/:!vH5:!vH6:!vH;:!vH;:!vH;:!vHD:!vH;<!vHD:!vH7!{hG=!{h&<!{h9<!{hF?!{hE!ws:<!ws==!ws/=!ws5=!ws6=!ws;=!ws;=!ws;=!wsD=!ws;?!wsD=!ws8!v#:>!v#/>!v#5>!v#6>!v#;>!v#;>!v#;>!v#D>!v#;@!v#D>!v#5!zrGA!zr&@!zr9@!zrFC!zrE!wR6@!wR/A!wR5A!wR6A!wR;A!wR;A!wR;A!wRDA!wR;C!wRDA!wR6!tH+B!ub5B!ub6B!ub;B!ub;B!ub;B!ubDB!ub;D!ubDB!ub3!z4GE!z4&D!z49D!z4FG!z4E!tn$D!w55E!w56E!w5;E!w5;E!w5;E!w5DE!w5;G!w5DE!w54!tF+F!uM6F!uM;F!uM;F!uM;F!uMDF!uM;H!uMDF!uM1!yZGI!yZ&H!yZ9H!yZFK!yZJH!vx6I!vx;I!vx;I!vx;I!vxDI!vx;K!vxDI!vx2!tD+J!u7;J!u7;J!u7;J!u7DJ!u7;L!u7DJ!u7/!y/GM!y/&L!y/9L!y/FO!y/JL!vb;M!vb;M!vb;M!vbDM!vb;O!vbDM!vb0!tB+N!tt;N!tt;N!ttDN!tt;P!ttDN!tt,!xVGQ!xV&P!xV9P!xVFS!xVJP!vG;Q!vG;Q!vGDQ!vG;S!vGDQ!vG-!t@+R!tY;R!tYDR!tY;T!tYDR!tY'!wxGU!wx&T!wx9T!wxFW!wxJT!v+;U!v+DU!v+;W!v+DU!v++!t>+V!t>DV!t>;X!t>DV!t>%!wBGY!wB&X!wB9X!wBF[!wBJX!uiDY!ui;[!uiDY!ui&1Ug01i4S4U!$[~&2Zg01jI!#K1%dsO2S4VO3Q!sH2kaS4Wp!#nz&!vXF]!vX&\!vX9\!vXF_!vXBI!ts/\Q!u,3]Q!u$-!uo$m9S4XQ1Jp+02^!%2L&Q!%2G'!%4r'2S4Yg01n;S4ZQ!s%7g01nZS4[!$W#$\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bQ3VO5!x=$!tJ>!tP&]!$\Z%4c!tW'dQ4b!$]F63@O1S4e!sT%f!sR%g!t6B!sN$!sP$h!s|1!t=$2S4i!twH!$m+,2S4j!to8!$_1'{O1S4k!sW+1S4lO2S4m!v1I1Q1!$q-%S4n!t@'o!u32n!s=%p!sy@~!sK%q!t|:3n!t5'r!sO%s!toIZ!v%/t!t'4!$]3$u!sE%v!syB3`!so'wQ4b!zy$!vCJ!$v,&!sf'xQ4bQ41!t>C8!sV'y!sV$:!t=H4E!t8/z!ui%!${^+!sR'!$e$$:!sR/{!t-I?!wN%|!s]'}!t1$!$|f'!v1H!%f#'S4~O2S50!tu&!$c~/4|O1S51O2S52!$cq$53!$cq$54!|XC6!t'$55O2S56Q4bQ52!w4Cw!sY%7O2S58!t^,41!tJ&!$e=%5!wM@!yb&5;Q4bQ3Z!}fIq!wL-5<!s`$f!s`?2m!sQ%=!sQ$b!t^@!|=%5>!uG+!v|$!uH%?!uH&@!sh@!#4&$5A!zB$8O5g01o9S5BO2!s$G!#:&Fa!#:&%`!#:&8`!#:&Ec!#:&A1!uT,`Q4YQ!#8E6aQ!#7t$!#7N3aQ!#77$!#6~3aQ!#6]$!#6,3aQ!#5\$!#5K3aQ!#59$!#4n3aQ!#4M$!#443aQ!#3u:aQ!#3O9aQ!#389aQ!~o%!~I4aQ!}}AaQ!}Y%!}/4aQ!|m:aQ!|S%!|=4aQ!|':aQ!{b:aQ!{P:aQ!{>%!{#4aQ!zm,Q!zhL!sh/b!xz;b!xz;b!xz;b!xz;b!xz;b!xz;b!xz<b!xz;b!xz;b!xz;b!xzBb!xz;b!xz;b!xz;b!xz;b!xz;b!xz;b!xz;b!xzU!#4bFe!#4b%d!#4b8d!#4bEg!#K@D!u;'d!zM;e!zM;e!zM;e!zM;e!zM;e!zM;e!zM<e!zM;e!zM;e!zM;e!zMBe!zM;e!zM;e!zM;e!zM;e!zM;e!zM;e!zM;e!zMV!sf/f!x_;f!x_;f!x_;f!x_;f!x_;f!x_<f!x_;f!x_;f!x_;f!x_Bf!x_;f!x_;f!x_;f!x_;f!x_;f!x_;f!x_;f!x_S!#4+Fi!#4+%h!#4+8h!#4+Ek!#4+Lh!z2;i!z2;i!z2;i!z2;i!z2;i!z2<i!z2;i!z2;i!z2;i!z2Bi!z2;i!z2;i!z2;i!z2;i!z2;i!z2;i!z2;i!z2T!sd/j!xD;j!xD;j!xD;j!xD;j!xD<j!xD;j!xD;j!xD;j!xDBj!xD;j!xD;j!xD;j!xD;j!xD;j!xD;j!xD;j!xDQ!#3NFm!#3N%l!#3N8l!#3NEo!#3NLl!yo;m!yo;m!yo;m!yo;m!yo<m!yo;m!yo;m!yo;m!yoBm!yo;m!yo;m!yo;m!yo;m!yo;m!yo;m!yo;m!yoR!sb/n!x%;n!x%;n!x%;n!x%<n!x%;n!x%;n!x%;n!x%Bn!x%;n!x%;n!x%;n!x%;n!x%;n!x%;n!x%;n!x%O!~pF31!~p%30!~p8!s=&!~p@33!~pL30!yT:31!yT:31!yT:31!yT;31!yT:31!yT:31!yT:31!yTA31!yT:31!yT:31!yT:31!yT:31!yT:31!yT:31!yT:31!yTP!s`/2!wf;2!wf;2!wf<2!wf;2!wf;2!wf;2!wfB2!wf;2!wf;2!wf;2!wf;2!wf;2!wf;2!wf;2!wfM!~:G5!~:&4!~:94!~:F7!~:M4!y9;5!y9;5!y9<5!y9;5!y9;5!y9;5!y9B5!y9;5!y9;5!y9;5!y9;5!y9;5!y9;5!y9;5!y9N!s^/6!wK;6!wK<6!wK;6!wK;6!wK;6!wKB6!wK;6!wK;6!wK;6!wK;6!wK;6!wK;6!wK;6!wKK!}\G!$ai%3!$ai83!$aiE3;!}\M8!xv;9!xv<9!xv;9!xv;9!xv;9!xvB9!xv;9!xv;9!xv;9!xv;9!xv;9!xv;9!xv;9!xvL!s\/:!w0<:!w0;:!w0;:!w0;:!w0B:!w0;:!w0;:!w0;:!w0;:!w0;:!w0;:!w0;:!w0I!|~G!$c#%3!$c#83!$c#E3?!|~M<!x[<=!x[;=!x[;=!x[;=!x[B=!x[;=!x[;=!x[;=!x[;=!x[;=!x[;=!x[;=!x[J!sZ/>!vl;>!vl;>!vl;>!vlB>!vl;>!vl;>!vl;>!vl;>!vl;>!vl;>!vl;>!vlG!|GG!$dT%3!$dT83!$dTE3C!|GM@!x?;A!x?;A!x?;A!x?BA!x?;A!x?;A!x?;A!x?;A!x?;A!x?;A!x?;A!x?H!sX/B!vQ;B!vQ;B!vQBB!vQ;B!vQ;B!vQ;B!vQ;B!vQ;B!vQ;B!vQ;B!vQE!{hG!$f0%3!$f083!$f0E3G!{hMD!w|;E!w|;E!w|BE!w|;E!w|;E!w|;E!w|;E!w|;E!w|;E!w|;E!w|F!sV/F!v6;F!v6BF!v6;F!v6;F!v6;F!v6;F!v6;F!v6;F!v6;F!v6C!{2G!$g`%3!$g`83!$g`E3K!{2MH!wa;I!waBI!wa;I!wa;I!wa;I!wa;I!wa;I!wa;I!wa;I!waD!sT/J!usBJ!us;J!us;J!us;J!us;J!us;J!us;J!us;J!usA!zTG!$i,%3!$i,83!$i,E3O!zTML!wFBM!wF;M!wF;M!wF;M!wF;M!wF;M!wF;M!wF;M!wFB!sR/N!uQ;N!uQ;N!uQ;N!uQ;N!uQ;N!uQ;N!uQ;N!uQ?!yoG!$jF%3!$jF83!$jFE3S!yoMP!v|;Q!v|;Q!v|;Q!v|;Q!v|;Q!v|;Q!v|;Q!v|@!sP/R!u6;R!u6;R!u6;R!u6;R!u6;R!u6;R!u6=!y2G!$kX%3!$kX83!$kXE3W!y2MT!va;U!va;U!va;U!va;U!va;U!va;U!va>!sN/V!ts;V!ts;V!ts;V!ts;V!ts;V!ts;!xTG!$lj%3!$lj83!$ljE3[!xTMX!vF;Y!vF;Y!vF;Y!vF;Y!vF;Y!vF<!sL/Z!tX;Z!tX;Z!tX;Z!tX;Z!tX9!wvG!$n0%3!$n083!$n0E3_!wvM\!v';]!v';]!v';]!v';]!v':!sJ/^!t=;^!t=;^!t=;^!t=7!w@G!$_F%3!$_F83!$_FE3c!w@M`!uh;!$Zf:3!$Zf:3!$Zf7!sH0!$Uf:3!$Uf:3!$Uf5!vbG!$UF%3!$UF83!$UFE3!$UFL3d!uM;!$Pf:3!$Pf5!sF0!$Kf:3!$Kf3!v+G!$KF%3!$KF83!$KFE3!$KFL3h!u2;!$Ff3!sD0!$Af1!uNG!$AF%3!$AF83!$AFE3!$AFL3l!to2!u3/n!$kJ-38!$kJ$CQ4!$nU&3s!$l3%D!$l3%E!u[K4!$81%4!$8184!$81E4!$81Ap+01A!uB+40Q!u0%!tr&g01oU!%%m%!%dlL!&pa%4HSHW!&p\$p,6HLFimgp+042!uP$!t<$O@g020kp!%^A/!s}&sp!sS$O6Q1Ug022>S5F!uG$O1!s8%3US5G!s8051S5H!u@&3p!%A&%!v<$!s=,!%;8/!sB4i!sB>!%1F,!sB4!%,F,!sB$1v!s%$G!'Qg+f!y,$I!&p+$!'3X$Q1{O2S5J!&hv$f2O2S5Kg026>S5L!t&&8f4f3O4!x,+!s++i234len'!xA$3i242P!s2%4!v&%7JS5M!v&,2!%gd$!sC&8ZS5N!v,5!&j\%Q1zO2S5OQ!sJ%4!u;,Q1z!ya'O2!s$3!{7G6!{7&5!{795!{7F8!}lD!y>%5!y+$Q!y9%6!s3&!wy'6!y496!y4>6!y4>6!y4>6!y4;5IQ5JQ5KQ!x[+;!x[;!xS%!xM+Q!xH+6!xH0!ww&!%lj2!x8+7!x8K!vV+7!vV27!vV97!vV>7!vV>7!vV>7!vVM<!vVT7!vV77!vV;8!vVH!{fG:!{f&9!{f99!{fF<!{fE!x%$9!x%2:!x%9:!x%>:!x%>:!x%>:!x%M?!x%T:!x%7:!x%;;!x%I!u4/;!vG9;!vG>;!vG>;!vG>;!vGM@!vGT;!vG7;!vG;<!vGF!{HG>!{H&=!{H9=!{HF@!{HE!v_'=!wr9>!wr>>!wr>>!wr>>!wrMC!wrT>!wr7>!wr;?!wrG!u2/?!v->?!v->?!v->?!v-MD!v-T?!v-7?!v-;@!v-D!zxGB!zx&A!zx9A!zxFD!zxMA!wY>B!wY>B!wY>B!wYMG!wYTB!wY7B!wY;C!wYE!u0/C!uh>C!uh>C!uhMH!uhTC!uh7C!uh;D!uhB!zAGF!zA&E!zA9E!zAFH!zAME!w;>F!w;>F!w;MK!w;TF!w;7F!w;;G!w;C!u-/G!uJ>G!uJML!uJTG!uJ7G!uJ;H!uJ@!y]GJ!y]&I!y]9I!y]FL!y]MI!vu>J!vuMO!vuTJ!vu7J!vu;K!vuA!u+/K!u+MP!u+TK!u+7K!u+;L!u+>!xyGN!xy&M!xy9M!xyFP!xyMM!vWMS!vWTN!vW7N!vW;O!vW>!#]'$g029n!#\i9O5!#Xw$;BS5P!#E:&2S5Q!tH$P!tC02S5R!s='i!s=0S!s='!|--2S5T!s='!vJ-2S5U!s='!u-/!zW$1GQ1ag02<SQ1T!'I''Q3DO2O2S5VO2S5WO2S5XO2S5YO2S5Z!y3GS!y3&R!y39R!y3FU!y3EQQ5Z!uQ$RQ5Y!teGW!te&V!te9V!teFY!teE!t\$1UQ5SQ5X!teG[!te&Z!te9Z!teF]!teE!t\$1UQ5TQ5W!teG_!te&^!te9^!teFa!teE!t\$1UQ5UQ5V!teGc!te&b!te9b!teFe!teEUQ5Vg02=f!&G=14d!~7++04cg02?4S5[g02?OS5\!sTAO8!~[%@ZS5]!#4'%d!sD,4!sD%AeS5^!sD<BnS5_!sD<D7S5`!sD'!~f+!#42%1SQ1!va%O1O6g02EBS5a!sr,2zp!sG-4!#:`&p+02\O3O9!#l<+d!%d10!%`g+!%g+-5bO2S5cQ4bQ1I!s|'5g02FK!vE3e!vE/dQ5[Q!vi5!sJ1!vi$Q!vd+e!s?,!#7j$^!s?;_!s?;!vU'e!vU<dO1O6Q!vP+e!vP/d!vP3]!vP1eQ52!v$$H!sT'5g02GZ!u\3f!u\/e!v$9!sJ1!v$2f!s?,!v$1!s?4_!s?;!v$'f!v$<e!v$1f!v$/e!v$3^!v$1fQ3sQ4^Q2N!sT'5g02H!|w4g!u\/f!v$9!sJ1!v$2g!s?,!v$1!s?4_!s?;!v$'g!v$<f!v$1g!v$/f!v$3_!v$1gQ3V!v$$O!sT'5g02J3!u\3h!u\/g!v$9!sJ1!v$2h!s?,!v$1!s?4_!s?;!v$'h!v$<g!v$1h!v$/g!v$3`!v$1hQ48!|+$!#A4%!v#$K=S5dg02LHQ3Bp!#xt8O6S5eQ4[Q4ZQ4[O1g02MTS5f!#DL%1_Q1_O4S5gg02N4!+Gb/3!&_dB!+Gb%5hg02O>S5ig02OiS5j!t>-O!'`Z'!+=,&S5kg02PAS5lg02PfS5mQ1vQ5jg02QES5nQ1cg02QeS5oQ4[Q1_g02RGS5p!u#%O2S5q!t,'!s}'Q!sD&!t3,rO<g02RaS5sg02SAS5t!ut$SmS5uQ!s3&TMS5vQ1v!s3%kS5w!s3'UIS5xg02UmS5y!s;'VXS5zg02W7S5{Q5{g02WWS5|g02X7S5}Q1vg02XbS5~!tz+60g02YES61Q!s<&!tr+62O4g02YlS63O7g02ZLQ!t;&Q5|O2S64g02Znf0f2Q5pQ2rg02[`S65O2S66Q2F!s9%\@f0f2O2Q65O3dg02\l!tM%f1O3O4S67i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q5kf0i287__arith!s<$8O4Q5iQ5j!wB+4a!xL&!+KW&K!'n7$68O2S69Q5lQ!xJ'Q!xE$Q5o!x#5rQ4aQ68!x0&!sb%:O<Q5s!wl$Q!wt&Q!wo&Q!wj&Q5x!vK,zQ!wV$Q5|Q!wL$Q62Q!w7+!sy%;O4Q63O7Q64Q67!v#%!us%!uj&69f0!u_,j!|?-]KS6<g02]kS6=!|G%O2S6>Q5eO2S6?O2e!x,$^KS6@g02_RS6AQ6>Q4[Q5eQ5gO4S6BQ!s:&!uv&!s?+CO2Q5dQ!}\&\Q5gQ5h!w0'[Q4\!|Q,WO2S6D!vv:[Q1_Q5qQ4\Q1W!{v'!sX$E!vld0!vl,!sy%F!vlDD!vl/!uC%\!yH,W!w\&G!uC:!u:$6E!y1&!x~fFQ61Q!xsFG!xs2\Q!xN$S6HO7Q6@Q!x6,\!x1,I!x1,!|%'!x62!s=+!|@2!vk$J!|8M!v6&!|,i!x4FJ!v,-!uy+CQ6IO2g02_nS6Kg02aBS6LQ1GQ2}!#:@+!+Xf$gp,1SO2O2S6Mf0!s\$a\S6NQ6MO1Q6KQ!s_%1a!&p8'3BO2S6O!s-&P!sw4Q6O!sv%Q!#5J$NQ6Q!sq/6P!tA%!t^&!sT'Rf4!sT&R!sT,!'|<$GQ3:Q3?O2!#UJ+!'y_p!s%423!#I}+!s$YS6S!#?O'O2Q3;!u\%Tf<!u\&T!u\0m!+#-&!u\/6S!#Xn'O2Q36!si%UfA!si&U!si0!+de$k!si5i!si,5!si%VfF!si&V!si/33!x0&!si4!xQ,34!si%WfK!si&W!tT0`!xE&!si2!xa%S6XQ32!sg%YfP!sg&YO1g02c2!#S0$!#@bEp,2HF!&x^%2dLS6Z!#Sk&:Q2J!y3O!+o~04!xdJS6[Q2:O2O3S6\Q1UQ!tO'g02eNS6]Q2:O1S6^Q2JQ6]Q6[O1Q6^!sW%_!sW/Q!|V%3S6`!s=/p,1SQ2|O3S6a!sU0!#``/S6b!sC1!&KO-S6c!sC1!&Fr-S6d!sC1!#_U&39O3S6eQ1UQ5O!sF-!#af5S6f!wG%f`S6g!u-4h!t/$g!u-9i!sC1!u-1j!sC1!u-1k!sC1!u-1l!u-'g!u-@m!ur05@!#53$Q3SQ2JQ2}!#D/-n!$E6$6oQ5!+,%&!+]Q%S6p!va1!&6v$!u^'!s]%q!{m$!t-01g!t-/r!sO&sQ6q!t-3t!t-7i!t-0u!t-6k!t-/v!sO&wQ6u!t-3x!t-7l!t-0y!t-6o!t-/z!sO&{Q6y!t-3|!t'4p!t'0}!t'53:!t'/~!sO%70Q6}!t'271O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7C!#4d$6\Q7C!#`\E58!#`\$57!#`\7!s=&!#`\?5:!#`\C!t\%1UQ6_Q7!$LNF5<!te&;!te9;!teF>!teE!t\$1UQ6`Q7A!teG@!te&?!te9?!teFB!teE!t\$1UQ6aQ7@!teG!+-J%5!+-J85!+-JE5!+-JD!t\%1UQ6bQ7?!teG!'{V%5!'{V85!'{VE5J!teE!t\$1UQ6cQ7>!teG!'sq%5!'sq85!'sqE5N!teE!t\$1UQ6dQ7=!teG!'ln%5!'ln85!'lnE5R!teE!t\$1UQ6eQ7<!teG!'fM%5!'fM85!'fME5V!teE!t\$1UQ6fQ7;!teG!'`f%5!'`f85!'`fE5Z!teE!t\$1UQ6hQ7:!teG!'[a%5!'[a85!'[aE5^!teE!t\$1UQ6iQ79!teG!'W>%5!'W>85!'W>E5b!teE!t\$1UQ6jQ78!teG!'SU%5!'SU85!'SUE5f!teE!t\$1UQ6kQ77!teG!'PN%5!'PN85!'PNE5j!teE!t\$1UQ6lQ76!teG!'N/%5!'N/85!'N/E5n!teE!t\$1UQ6mQ75!teF6!'Kn%5!'Kn85!'KnE6!'KnD!t\%1UQ6pQ74!teG!'JU%6!'JU86!'JUE6!'JUD!t\%1UQ6tQ7!&eJF6!#BN%6!#BN86!#BNE6!#BNE!t\$1UQ6xQ7!$2lF6!#BN%6!#BN86!#BNE6!#BNE!t\$1UQ6|Q71!teG!#BN%6!#BN86!#BNE6!#BNE|Q71g02h;S7Dg02h\S7Eg02idS7FQ1Jp+06Ag02jjS7G!sy$g02knS7H!#kW$lKS7IQ1vp,1SQ!s0&2sp!s1%!#Mj+!s5&i!s51l!s51p!s51!#Og'!s6&!%:r&!s6'D!s62H!vS$!s6,I!s612N!s62O!s6'5sQ1vO1O3!s$;g02lkS7J!s0$n2S7KQ2G!sd'2K!s0+!tP+1w!#t&$6@O1O1O4g02o7S7LO4S7MO3S7Ng030;S7Og031CS7Pg032KS7Qg033SS7R!&lE7!s%XbO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7!sv$cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kg034[S7lQ5bO1O2S7mQ3WO2S7nQ3?!tn$[O1Q7lQ1_O1O4S7oQ7IQ7Eg035cS7pQ2ug036k!sI'!sQ/q!sQ%Q7OQ!vO%!tB%rO1S7sQ4~Q4bQ7QQ7P!s+$!si$51!tT%t!tT&uQ7l!+O9$7vO2S7wO4S7x!s~-u!tu:y!sJ'!tS/sQ55!tC$tO4S7z!s@-kQ51!s@$!xG=!u-%{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O4S85!t01b!t0,!sK%6O1S87O4S88!sP'pQ65g037]Q87Q!sl%9Q5sQ7EO1O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8Ag038OS8B!~}'!#\%%Q5cp+024g039dS8C!$x1'8DQ1GQ1_Q3s!#ga$1_!s?&E!s4&5DO2!#4S'000S8Fg03:US8GQ1W!wr%8HQ6!so+WO!#qo&!so%I!sd1J!sN&1!s_$KQ5Bg03;=S8L!su%f1O3pB0000i292HapB0129S8MQ!sS$Q8E!#61,9S8Ng03;aS8O!ua$3LO2S8P!#d_%1_!s7&Q!s4'MO2S8R!t`1SQ!uA%1\O2S8T!uA,1!#t2,]!u|3U!t^'!u-$1\!u-,!u$'V!sH&!ss&!sh/!sF$W!tF&30O2S8X!va-0!va,1!tF3Y!tF030!tF5Z!tF0!sh0!sF$[Q8C!vK%!wf$\Q1`Q!x],?!t?3]!tu&2BO2S8^!tu,2B!tu+2C!s\3_!tu02B!tu5`!tu0!sh0!sF$aQ8C!&oH'8b!sN&41O2!t|-9!tF3c!s\$!+V=%8d!s\'8!s\/4!s\4eQ8CQ!&r$&8f!t+'2O2S8g!t=-3!s_3h!v;'RO2S8i!v;-R!v;,S!s\3j!v;1R!v;5k!v;1S!v;3lQ8O!#fC,!|Z$mQ1mQ8K!xf'OO2S8n!tG1oQ8CQ3V!u^&p!sQ'V!v</3Y!t}3q!t;$i!t;0rQ1j!t;-PO2S8s!s]1t!s]$!#b|'!}?$uQ1qQ!}E,NO2S8v!s]1wp-0Q1v!#x82g03<RS8xQ1vf1O2S8y!#xB&g03=0S8z!#xG6g03=TS8{!#xc8!#~;@g03>8S8|g03>_S8!s<$13O2S8~!#y7%S90g03?BS91!sp7f3O6S92O7S93Q4RQ5{O1Q90O8!#yo:i2:4__x1!xt$:i2;4__p!s4%;S94!v7&!#wR%_f0O2S95!v+$96!s:&!s3$7!yC-:!s+$;S98f0Q!#zJ%]O2S99p,1Sp+06NO3!#{3$i2<9__sat594!tf%<i2=!s9+!ts%=i2>!s9+!u:%>i2?!s9+8!s9$?i2@!s9+9!s9$@i2A!s9'5!#|M$Ai2B!s9+1!s9$Bi2C!s9+2!s9$Ci2D!s9+!ty%Di2E!s9+4!s9$Ei2F!s9+!u4%Fi2G!s9+!u4%Gi2H!s9+!u4%Hi2I!s9+!u4%Ii2J!s9+!u4%Ji2K!s9'6!u4%Ki2L!s9+!u4%Li2M!s9+!u4%Mi2N!s9+!u4%Ni2O!s9+!u4%OS9:!$-'l2|O2S9!$'|C!#4M%|O2!$$}&S9<Q8DQ8F!#;Y&KQ3_O1S9=O2!#52+!s4$!#;^%VQ1W!s7$S9>!#3>0!#5:/9=!#5:2!#57/!sb0!sC$HQ8JQ8MQ8NQ8PQ8SQ8TQ8UQ8VQ8WQ8XQ8YQ8ZQ8[Q8\Q8]Q8^Q8_Q8`Q8aQ8bQ8cQ8dQ8eQ8fQ8hQ8iQ8jQ8kQ8lQ8mQ8oQ8pQ8qQ8rQ8tQ8uQ8wp-0!#3~8Q!#3o+Q!#3j8Q!#3e992Q!#4#Ug03?fS9?Q1vQ8~Q9;O3S9@Q8|g03@IS9A!x[$FQ10Q2~O1O3S9B!xW'!#4594O6S9CO7O7!#44'!ya@!t=$Q!t8/3_O1O3!t5&!#4n<!#4f$!#4^$i2P4__p!#R/$P!v},1Uf1!#4q&af0!zj&DQ31O2f!$c`%!sA$1!sA$!y13!#4}%!s+$Pf0Q3IQ1`!#4x%5XO!|\%!}|%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Oi2Q!~7+!v8%Qi2R!s9+!vE%RS9E!|t'!{M~!{M8!{GC!#;oU8~!yD$!zo'!#40$5bO2S9FO3S9G!#;s'H!z5BGQ61Q9@!y}'7!y}A!#;Q'f0!y`%!tB%IO2S9JQ1cQ9IQ9D!#YJ$112:f0p,1SO!#7O$!y8~!y8AO:Q2XQ5u!'~9$9KQ9KQ1!+,v$?Q9KO1S9Lg03@lS9!$gm%6B!,%C&3AlS9NQ!#[3$CQ7HQ1vQ!#[%~!#[%SA!#[%1A!#[%1A!#[%1AO!#[%EQ7JO3Q!#Zw'A!#Zw'A!#Zw'A!#Zw-!'DQ$4Q7LO4S9OQ7nO2!$5O$1!#V,&O4g03C0S9PQ9K!#A~$Q!+/|%vg03CRS9Rf0O1Q9NQ9O!#V['2O3S9SO2i2S2bs!zE$SO2eQ!#_u+Q7MQ7oO4eQ7DQ7EQ7NQ7qQ8@Q5q!t+%Q9N!sJ$!sx'S9TQ9TO3!sk4qO4eS9U!sn-xQ8?g03DOS9V!sQ+!%lj&Q54p+02ag03E]S9W!};$4!w0$!tE$54f0O3i2T1z!u-$T!$Fi%54O2Q3K!sR$!,/]$eQ3LQ5n!#]4$9XO2S9YO2S9ZO2g03F;S9[Q54Q9Zg03F^S9\!#MO'9]!'P%&vQ3XQ1_O3S9^O1S9_!tT'2Q1a!t1$XQ53!tH&!sd'`!#d>+S9ag03G?S9b!sF,cQ8I!#F{'Q9`!#?k$9`!sE$!#8s&S9dg03GfS9e!s`,fQ1c!t`&2S9g!sk$!s7$!sk%GQ9`!sB$!sk,hg03HMS9i!sk,jQ9^!u='3!uS$!sS'kg03I3S9l!sS,m!sS,9`Q5!uO-n!sd$!s=$1vQ9\!#Z%&Q!vC+3s!vC-D!vC%!#ZN&9o!vC,Q9b!sc+!v80o!v8&o!v80Q9e!t:,!uz/o!uz&o!uz0Q9i!sU,!uo+D!uo-Q9l!sH59oQ3s!sH+5D!s:&!ua$!#Vs'!ub+!s8$!uc,?!uc$!#WB+9p!ud0!sf,!ue0p!ue&p!ue3!t>-!uf/!-,Q$Q9p!uf3!sV-!ug+?!ug1!sI69pp,1S!ui,?!s;%!xL'V!xL3V!ug,3Y!xL&!#T@%9q!xL2V!ue6q!ue&q!xL5V!ud6q!ud&q!xL5V!u@23Y!xL3!sH39qQ3V!sH+3Y!s:&!ua%!#ZJ%!ua,41!xJ-9!ua%!#Zo&9r!ua1!sc'!ua0r!ua&r!ua4!t:+!ua/r!ua&r!ua4!sU+!xF+9!ua2!sH49rQ41!xD,9!s:&!ua&8!ua38!ua,4!ua'!#\t%9s!ua28!ua6s!ua&s!ua58!ua6!#f+%9s!ua58!u?24!ua4!sH39sQ48!sH+4!ua%s!ua&!#[>09t!#81+1W!#81%uO1S9!#9_&!sV,a!-0}%!$AW-!sk%wO2Q3P!#8=-xQ9b!sL3yQ6DQ1UQ8s!ul$P!,pn%!sY'zQ9e!sY3{Q!$Xt$!#87$|!vO&1W!t<$Q1G!sl$!#87/}Q9i!sl3~Q9u!v9'w!#88-:!v^$!sT1:1!sT,3!%&/+!sZ,2!sk$!sC%!vp%!#`E/:3Q!vZ,l!vZ7!sU14O2Q3O!vZ-:5!vZ$!sL16!vZ'n!vZ$O!vZ1:7!vZ$!sY18Q!vO0O!vO&O!vO1:9!vO$!sa1:!uy,:4!vO0;!vO$!sT1<!vO-!#cK+!sZ,=!sk$!sC%!vO%!#az/:>!#?L,L!zA%:?O1S:@!ve'p!ve03L!$Fe0!sk$AO2Q3N!ve/B!ve$!sL1CQ!#kM%!s4$!vp%v!vp$N!s:$!v5,E!vp$!sd1F!sP$!tq$2S:G!}u'L!tG$!v{$N!v{2H!v{$!sl1IQ:?!v{'A!v{0J!v{$!sT1K!sT,3!'xJ+!sZ,L!sk$!sC%!#=&+!sa$MQ!v`'!#=,-L!'YN'!sK$NO2Q3M!vV/O!#=0'!sG$PQ!vF&R!uc$M!vF2Q!#=-'!sT$RQ!v60M!v6&M!v62S!#=4'!s\$T!v1-N!v10U!#=:'!sO$V!v+-M!#==-S:W!sa$v!t:$vf5Q5pg03IYS:Xg03J?S:Y!xg'O2Q:DeS:ZO1S:[Q1UQ95Q1cf0!sD&S:\f=Q!sE%]!#7y'f8O2S:^Q1cf8!sO+_fEQ5pQ:XQ!t,%!}L%Q6DeS:`O1S:a!sf,@O2Q1cf@!sK&S:bfMQ!sL%c!sL,H!sL%H!sL+dfU!t10!#9E$Q8IeS:eO1S:f!sc,P!sc%P!sK&S:gf]Q:eO!#Z?'_fX!sI%X!sI&fe!sF2!#HT$f!#HS&fm!sF2h!sF%h!sF'u!sF2!#CC$f!#CB&f}!sF2x!sF%x!u>'5i!sB+Q1afz!%sh$:hO2S:iQ1cQ:hQ9ZO2S:jO2Q1UQ!s<+!#LM-!y4%kO2S:lO2S:mO2g03J`S:nQ:iQ:j!s+$mg03KIS:o!s4$iQ5pp-0Q:iO2O3Q5!$s3$!~l$1vf!#c\$!#dE$v!#PT$KoQ1cf1f0O2O1i2U1y!sJ$U!sP%S:pQ:hQ:h!#NG%:hO2Q9ZQ:lg03LMS:q!t-'!s%/V!t:0!s19V!sS&!s~$g03M3S:r!td+MVS:sQ1V!tg&4O2i2V1m!sc$Vi2W1n!s1$W!vK$WQ6EQ9YQ:kQ!t^9e!t^Fe!t^/Q!tY'Q:sQ1e!tT,!tO%!tJ&!wi$!sW&!wr%tQ9XQ3Lg03N:!$lc%!s|&nQ5n!tI:5m!#RD&nf0O1!t3&2Q4bQ3LQ:tO<OBOBS:uO<O6!#_s0!#_m:!#_g-!#_U-GQ1WQ!yh%v!#jH+:kO!#jH&:l!#4}&!#40&w!#j@/:k!#xT3:x!#jC/!sh0!sF$y!#e&&!s%-7IQ5tg03N_S:zg03OKS:{!xi%P4S:|Q1vQ4`O2S:}Q!s?+]S:~!s1%QFS;!sz$2i!$[8&;1Q!s]&^O2S;2O3!s_%!s<'!%$@&S;3g03QgS;4!sr%RPS;5!x1+;6!sW'[O2S;7O3S;8O3S;9!$7-$3S9S;:O2!u8+SeS;;!t9'~Q1vQ!tX,aO2S;<O3S;=!t[1_O2S;>!s:&;2!s_4]O2S;?!#\I':z!sQ'8!sn1bO2S;@!sn-!s/%?Q!uS$Q;6Q;!#]9-;:!#4L$!#e1$!s9$!#zV+TQS;AQ1v!#r/&f1Q!s6%!s<15!s<:!#{:$5O2S;BO4f5!sA'O4!s4$!s[/!s+%!sW%3O2S;C!sU/!s202!sY64O2!sV;S;DO4O4O4!#osC!#|v:ToS;E!#h,T!#gv$!yX%Fg03USS;GQ60!#gL&6!#o:H!#}U%XO2S;HQ;G!#i#$g03V:S;I!v#$F!sK'1!'xW$2O3!s8&4eO2S;J!#oh-!tC'!#rqP!#whB8|!tR,3!+#B$;K!#j^&;L!sfA;KQ61!#qm/1!,i6&O3S;M!#jv+!u3C!s=9!x+W;MQ!wt1S;N!#t3I?!sf$H!#mg&!v&$OO3S;P!x,+Q!x$&MQ8~O3Q;KO3S;Q!wk+S;R!uaC!u3AJ!u30!xb};H!xR+S!smX!vK+9;O3S;TQ8|Q!#xe'S;U!#xh:!wW$V!y&1!u<\!#ra13?O2S;WO3S;X!tX+Y!w8BX!{%1<O3S;Z!zw+O8!s$'!#ry@i2X4__x!#>,$Xi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[!s+$;!#<C5:?g03V]S;[!#<o$!#Jr$f!#iD'Lf5O2f3!#[-,!#F?'4!#F?$4!#F?&9^Q!sl'S;\!#Qh&af4!{I$!#\4'f3O2f6!sw-!t@%5Q!,v8$!t+'5O2S;!#K;'af5!#{{$31O2f9O!%&x,_!sD%!w[%^!#?|$;^!-L$%!#?~-!s+8!#|f&X!s+$Y!s+$Z!s+$[!#|~$f0Q3IfHp+01GfGp!#|~$1HfMf=p+01Mp+06Up+06^O;!wp$!#w#kO4i2\2H!$-?$\i2]2H!y$%]i2^3H1!#x>$^i2_3H1!yH%_i2`3H2!$0n$`i2a3H2!s@%ai2b3H3!s@%bi2c3H3!s@%ci2d3H4!s@%di2e3H!$4l%ei2f2r!uF%fi2g2q!s2%gi2h3H!$4X%hi2i3H!$4x%ii2j3H!$5@%j!sk'k3H!$5y%ki2l2r!t+%li2m2q!s2%mi2n3H!$6Y%ni2o3H4!$%#$oi2p3H4!$2}$p!tr'q3H4!uu%qi2r2r!t+%ri2s2q!s2%si2t3H4!tr%ti2u3H3!tr%ui2v3H3!tr%v!s+$ci2w3H3!s`%wi2x2r!tY%xi2y2q!s2%yi2z3H3!s3%zi2{3H3!tr%{i2|3H3!tr%|!s+$bi2}3H3!tr%}i2~2r!sR%~i302q!s2$30i313H3!tr$31i323H2!tr$32i333H!ya%!s~&ai343H!~l%34i352r!s?$35i362q!s2%6i373H!#3?$37i383H2!t:%8i393H2!sM%!v#%`i3:3H2!tr$3:i3;2r!xs$3;i3<2q!s2%<i3=3H2!tr%=i3>3H1!tr%>i3?3H1!tr%!{C%_i3@3H1!tr%@i3A2r!t+%Ai3B2q!s2%Bi3C3H1!tr%Ci3D3H1!tr%Di3E3H1!tG%!{q%^i3F3H1!tM%Fi3G2r!s2%Gi3H2q!s2%Hi3I2H!td%Ii3J2H!tc%Ji3K2H!t\%!$$E$]i3L2H!t<%!$$Q$0i3M1q!s7$Mi3N2H!v@%Ni3O2H!tX%Oi3P2H!u3%P!s[$\i3Q1H!s7$QO3O6O8Q2XQ!$%%-9LQ!$$t050O1Q4bO4Q!#|~+Q!#|y%54O3!#O$%SO2e!srD1a!#}T&sO2S;_Q4~!#~A$!t,9!sR&wO2!t51!#},1x!#}r0yQ8>Q!$S552p+024Q9:Q9<Q!$1e~!$1e~!$1eF!#Bq$`!#=w'a!#=wA`!$1Za1O2S;bO2S;cQ1cQ;b!$1Z~!$1Z_!z[Ju!$,s5!z]%9S!zF>y!$,:3=Q!$+\/zQ8<Q!$+W-!&l7%!zZ&]Q!$+R%2Q!$+R+2f0O!#A]$T!zp~!zp_!ysC;GQ!zK+!yqE!um%;bQ;bO3!yX~!yXT!$/>%9ZO2Q9[!s1%!#d%%8gQ1c!sC'S;d!#Ci$!s<+:lO2S;eO2Q:nQ8gQ;d!s+$eQ:oQ8gQ8g!#cL%8g!#cLA:p!yC%!#_$&2!#b}&Q!#^m&!y7~!y7,:vQ:wQ:xQ:y!#55T!$H=P0!#MzA!$FT31[!#S`$f!#5T'g!#M_g!#6M,h!#6MF!#M8/!#6OG95Q1GQ9D!$Ty$;i!#JF11!#6f%jO2S;kQ1cQ;j!#JI2!|:+p+06PO!#G?$!|?~!|?A!s+$Q!s+$RO4!#?TI1aQ;_Q55!#>UEt!#>UAz!#75/85Q8;!#6{/!%pr+!$sK$!s0'p+01L!#71%!sE-!#~O'!$@+&!#7?~!#7?~!#7?$8~Q;GQ!$^5'!zaAS;l!uw+f0!uo%1!s>$mf0!v0&UO1!#7I~!#7IJ!wx,!#7P&!s8/!#tZ0!s?'O2S;nQ1c!sc2S;o!};%!sC3!#7w$p!#7w$;nQ;o!s+$pQ:!s/%n!#7w%;n!#7wD!z?6!%c8&!tm,!#84~!#84W!$UR$!s%5Q!#ZC1!s%+7IQ5t!#lI+!#l@$7SO2S;q!#l7&<!#lI+!#nI$r!#l6'!sf&!#n:'!#l`%5!t+$WO2S;sQ;@!#ol';=!sh$!#mc/7!#nu2;qO3Q;<!#mBA!#l:;6O2S;tf8!#kV-u!#l178O2S;vf7!#l4,4!#mG/1!#mv13Q;B!#lFG!#;|9!#b78:O6S;w!s[R;O6S;x!s[R<O6S;y!#dd`!#gm$6!#lo'!vc$zO3S;{O3!#dz/!tT;=O6S;|O7!s$%!#hD_!tR%2]O2Q;Gg03W:S;!#>'$zQ62!#nB'S;~!t5a~Q;GQ;{!su'<0!#iVv!$gv%1O2S<1Q8|Q;z!t?+2!vk;>O6S<!#k7~!w&'jO2!t\+4!t\;?O6S<5O7S<6!t_z61!#lp+!tT;@O6S<7!v2~!v2&1L!v2-8!t\;AO6S<9O7S<:!zC`6F!#uI/!%[O%!tM';!t&m2!t&3<!#HvB!#J,B8~!#HI/S<=O7S<>!#na+!#niH!s+$X!s+$Y!s+$Z!s+$[i3R4__x6pB013Ri3S4__x!sZ$3Si3T4__x8!s4$T!sV$;!s+$Pi3U4__p3!s@$Ui3V4__p4!s4$Vi3W4__p5!s4$Wi3X4__p!t-%Xi3Y4__p!t-%Yi3Z4__p!t-%Z!#<mS1Uf8Q1Uf9Q1Uf:!#nZ+4!$Ej$f5O2S<?!#nd&;O!&P_&!#Cx$8Q2Jf6!%aM-!#p{+!se$7O2!#oh'21f8O2f?!#L-,f:O2S<@fA!s:&cQ1_f9O2fC!sK/9O2S<AfEO2S<!$0-$W!s:%CQ<CQ1UQ<AQ1cf9!#p/J!#pGY3R!s+$S!s+$T!#pY$!s+$P!s8$U!s+$V!s+$W!s+$!sn$3!sn$3Zf0Q99Q1hQ!%vI$1]O2S<DQ27Q3HQ33Q32Q1`Q2Ip+06WO1!$FV,!$ec'!$fa&!$C8$!$K_'!$H?'H!sb&p+05Xp+06Ap+06Cp+06Jp+06Lp+06Op+06P!-ws+D2O!#Gi$!#Ou~!#Ouw!#OT%kO2S<EQ51!#P$D84!#P$@85!#P$08Q8:!#P$/!&Dv+!#Hg$!s0'p+01M!#P$&!sE,!#P$'!$j>&!#P$~!#P$I;lQ!#NZ$!tb$!#NZ~!#NZN!vR+!#NZ'!s8-!#NZ0!s?'O2S<FQ1c!sc2S<G!#3B$!sC3:lO2S<H!#NZ$<FQ<G!s+$HQ:o!s/$F!#NZ%<F!#NZE!xq5!#NZ&!tm,!#_h~!#_h~!#_h1<>!#<l'<>!#]IMcf0Q2SO2S<I!wW%97Q1cf1!s;&J!#]52!vY&!#4n$67!#];~!#];~<EQ5b!#49E7!#49A8!#490!%IS'p+06;Q1G!$sb%84O2!s1'7O2!so69O4eg03W]S<K!st%O2O6!s$3g03X>S<L!#^g/!%K1$oQ8AO3O4S<MeQ<Mg03YE!s?$!t6'BQ9OO3!sU&89!s/'!%Kr&!%LM+!%M`'!%N''!%N='x!sA4o!%L=+!s$3S<Nf0O4Q!t}+BQ9OQ<NO4S<OeQ<Og03ZSS<P!w@$!-%1%6DQ2gO2S<Q!-m<66DQ3iO2S<RQ3jO3S<S!sG6lO2S<TQ3mO3S<U!sG6pO2S<VQ3tO3S<W!sG6vO2S<XQ3yO3S<Y!sG6{O2S<ZQ3|O3S<[!sG6~O2S<\Q42O3S<]!sG545O2S<^Q4;O3S<_!sG6=O2S<`!-7I,S<a!sM6AO2S<bQ4DO3S<c!sG6GO2S<dQ4IO3S<e!ty6RO2S<fQ3[O3S<g!sG6^O2S<hQ3cO3S<i!sG6eO2S<jQ3gO3S<kQ5BO2S<!wL$mO2S<nO2S<oO2S<!w?$qO2S<rO2S<sO2S<tO2S<uO2S<!w<$wO2p+04mQ<PQ<SQ<wp+04i!s4$UQ<vp+04e!s4$WQ<up+04a!s4$YQ<tp+04]!s4$[Q<sp+04Y!s4$]Q<rp+04U!s4$_Q<qp+04Q!s4$aQ<pp+04M!s4$cQ<op+04I!s4$eQ<np+04H!s4$gQ<mp+04D!s4$iQ<lp+04@!s4$kQ5Bp+04?Q2a!$Ha$!s$9!vZ,<QQ2hQ!%+h'D!%+h~!%+hZB!%+h1B!%+h1B!%+h1BO!%+hTB!%+h'B!%+h'BO!%+h,B!%+h-<xQ7QQ7sQ7lQ2!$HZ$<yO2O!-@O/<R!vy&!sT&kQ7lQ3U!sT%z!sT4T!sT-v!sD4V!sr7!,@3$<{!sT4X!sT7x!sT%|!sT4Z!sT-lQ1WO1S<}!sL4\!sz640!sz%~!sT4^!sT1!%_r,47O1O2!%Zj$7vO2S=0!sd4`!sd-k!sD4b!tX7C!tX$=1!sT4d!sT7H!sT%2!sT4f!u-3<z!ty/3!sW4h!w17a!t,%4!sT4j!sT79!sT%5!sT&!'{84!s$/S=6eQ=6eg03ZnQ<x!}l&IQ6=!$Qk$\6S=7O2S=8Q!&\B$=7Q1WQ<yO4Q7IQ!s=/3hQ<z!s=6kQ7v!s=6oQ<{!s=6uQ<|!s=6zQ<}!s=6}Q<~!s=544Q=0!s=6<Q7k!s=6@Q=1!s=6FQ=2!s=5!&Nk&=3!t]6]Q=4!s=6dQ=5O4Q5sQ=8!#3L>O3S=9O3S=:eQ=:Q<PQ1!&G8$c!#S|$]O2S=;!#WD%!#KZ%!&zP%S=<!sM$2sp!sN&=O2S=>!sQ&3!'V>$!&A|'!sH$?O2S=@!ss'j!sH$i!sH0AO2S=B!sH'm!sH$l!sH0CO2S=D!sH'q!sH$p!sH0EO2S=F!sH'!0+\$!&B5+!sI$GO2S=H!uL/!+,S,2S=I!s[$!#W1+!/:{$4O1O1S=JO2S=KO2S=L!sh1D!sh-M!sh$D!sh25!sh%NO2S=OO2S=P!sh1Hp+06!~i&Q!#vk+CO1Q!s[%RO2S=S!s[1I!s[-T!#Ol+CO!#KC%=UO2S=V!s[0!#9p$!s[&WQ1c!s8,!t8&XO2S=Y!s[1O!s[-Z!s[$O!s[1[O2S=\!#@H$=!w0$^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2!zB$`Q=;!#V1~!#V1?94Q98f0Q!%[L+QO!%[L%!s+$!#V3~!#V3:!v&&!up/!v65!%UPwQ!$46o2Q;gO7S=h!$^gH!#i?%!$43'=i!%SgH!%SV-;iO2S=j!#T;$!~\%k!#d23;f0!%S2+!x^~!x^JO4Q<PQ=>Q=g!s/$<Q==!{v~!{v@!xrs!#w:E3BO2S=lQ8|!$0g,92O7S=m!yO+!%gS>!xz8Q1GQ3Bf0O!/wh$=nQ!%g36f0Q1^!&Zf$+06R!~X~!~X~!~Xh!s%D!~ys!s@;C!$&UQ5O6S=o!s[R6O6S=p!s[;;V!suR8O6S=q!s[R9O6S=r!tR<!$-2;!$,o<!$,T<;!wP<<3!#7;C!$,M-!s$;!}_+!#7[KB012PpB013U!s+$V!s+$W!s+$X!s+$Y!s+$Zi3[4__p9!s4$[i3\5__p10!s5$\i3]!s5$1!s5$]i3^!s5$2!s5$^!{>K!%ea%f2Q1Uf3Q1Uf4Q1Uf5Q1Uf6Q1Uf7!#yB4f;Q1Uf<!$U%$31!#Lr<Q!#9x6!#vZL!s+$!#wJ$\!s+$]!s+$^f0Q3CQ3<Q3;Q1qQ36Q1mQ35Q1jQ34!#vs'!#52&5YO!#4r$!#;+~!#;+F@Q=fQ<PQ33Q=?!#;+~!#;+~!#;+O!$/~$!#:y0!#:v^c!%{8%f1O2!#:s;h!#|?++06P!#:w~!#:w~!#:wt!vd$!s%:!$BM1!$BB+@!$BK2!%39&Q;>!$Aj%S=s!s,%t!$B[&!$AM'!$AK=!%/H2;vO4S=uf9!%-^6t!s=/!$A7,!sq79!$A|%9O2O4!su03!sP24!$BT/7O2S=v!t71O!$B3\!#:Jp!$A:E8~Q!$@y3S=wQ<3!$@ag!t3&!s2$43O2S=x!$7?&NO2S=y!tI%!$?s+=z!$8I`0Q8|Q=y!su+{!$?1~Q1vQ2yO2S=|!#4[&!s^@=|!tl$x!#>Z'S=}!tnC!$?b[;SQ!$>uF!$<ZD!$;x,=iO8S=~O8S>0!$;0dpB013R!s+$S!s+$Ti3_4__x!#@I$_p!#A/F!#4_O!#?v3!$:?%0!$9X%4O2S>1!$:?&<!#?x'!sL%8f9O2Q<?O2Q<@Q!$8y%Gf9f!$O=$!s7$!$9t&:^!$9m$GQ1Wf8O2S>2Q>2!%O:$!&CY3>3!$9Kz3_p!#AuE!$9E$<D!$940Op+06XO1!#^:%!s0$M!s0'!$9H4!$9?:!#<E+5Yp+06;p+06<p+06=p+06!sx$Q!$99/!#;t$!#BW~!#BWFBQ=eQ<PQ1jQ=A!$wm~!$wm^!$GD\!#B='!#B8LS>4!|S$!{:$0!#B'3S>5f0!xp+!x@%!$1/~!$1/F!#Uw~!#UwV!#4H;!#B%2!#Ax@r!#n^&!#ApZ4Q=vO4!$\E-!#Am+Bf3!$\\,>6!#ApA8!#Bc$>7!st08!sL5u!#AP`!#U6~!#U60!s@:=wQ<5!#Tr7!u@:!#@ZD!#@,D!#>_D!u>;4!#>=H!$Tu+=~O8O8S>!#=ls!#=^GB!#Wg+!|KT!#Vj<!#=w2!/?b$31O2S>9f=!#Vu/!sP%7!#=D$:Q>1O2Q<A!#=c$Q1G!#>=$!#=t'B!$Pc-7O2S>;fD!#>0'!s7$<Q1cf7!#>,3!#=|t!$PIT<DQ3G!#XI1!#>0Y!#>#'i!#>#I!#=y~!#=yPDQ=dQ<PQ1mQ=C!#=y~!#=y?>4Q!#<$$l!#<$'HD!#<$~!#<$~!#<${!~d<!#<$2>!$qs0sQ;2O3!$q_&!#;uE!#:P&2Q!#;A&D!#:S\!#j7;!#it<!#iY~!#iYH!#V5I!$pI02\O2S>=O3S>>!$pI2<3!#iu;!#TDn2Q8|Q>=!tD+5!t6->!#:pa!#:^OB013!#;N$\!s+$]!{;T!#jkGQ>9!#QZ+!#:e+!#:3$!$5,$f4O2f>!#:I-6O2!%xo$UQ;]!#:d$G!$er&>?Q1cf5!#:PH!%U0C!#:2L!s+$!#ky/!#:D'2;Q3F!#kp7!#:/,D!#Q9?!#:/'J!#P~2O!#5x$!#9}~!#9}FFQ=cQ<PQ1qQ=E!$1O~!$1OG<D!vx+!vN$!$1T~!$1T~!$1T~!$1TY!#6WH!$'l%9!%m]$|!$1W+!#y+V!#wV-!#G0%39O!1D/&Q!$1c:q!xr~!xrV!|7&HQ=b!|7$tQ=Gp+055!$+/~!$+/b!#8$9!#@F3=t!#TtL!#SU,tO4f2Q>7!#TM3!sJ,=vO4S>@!#o%';B!%21-S>A!#T>~!#T>~!s@%5!s@<7!s@<9!}U<!$,K8BO6!sXRC!sX=!~^I!#p-%MO2S>B!%3LIDO6!#BA2!#BGH!#qtL>O2S>C!s4&37O2S>D!tl%>B!#b&2!#C\n0!t1$D!uwBEO6!ucb!t7&C!uB~!uB%!#GV%x!%,j+>E!uM;F!uMG!|b;S!s|;G!s|0!#r%xp!#G[dB013^i3`5__p1!%-X$`i3a!s5$!%-Y$a!#7-e!#\'=f=Q1Uf>Q1Uf?Q1Uf@Q1UfA!#\D,f5!#s2&!$Z49Q1GQ>:f6O2Q<B!#\<'!&Ar$!s0$JO2Q!#r]|!$5Nf!s+$`!s+$a!#He+DQ3E!$5`@Q2AQ2>Q1z!#?1+!#s$9!$V<&!#Hw'Gp+06Hp+06Ip!#s%8!#>V$!#?v~!#?vFLQ=a!s/$IQ=K!$6Z~!$6Z~!$6ZO!%Bi$!$6ZlGQ21!$6ZB27!#bQ,+06K!#KX~!#KXN!xX~!xX~!xX,!#KXB!$Ea$!%HW%6O2S>F!#KP4!shC!'29'=J!#;7'!#L&Vf0!tR$O2!$Vi$=!%'y1!yD,2!yD~!yDW!#32%PQ=`!s/$MQ=O!$Bf~!$Bf~!$BfP2!#32r!#]k&!#37B;!#[Y,+06J!#37~!#37~!#37~!#37~Q1v!+4~$!#34]N!#GE,G!#37Z:!#37,N!#37:8!yD~!yDW!#37%SQ=_!s/$QQ=R!yX~!yXC!#Ge>!%cv8sQ;<!&TY+!&Re'}!#q=+!%cv>@O3!sR$!%cv5!$-]>B!%c@/!%cg0=vf6!sC-!%c]3CO4S>H!{{C!%^uD!%^H[<2Q=r!#OO[<4Q;wO7S>I!sg[8Q;xO7S>J!uXD!$CtN90!$,#$K!#Plr!#Pf1!zbA2FQ1vf6Q2Jf4!+8B/>L!sB&1Q<?O3S>M!#Ei+6!&FD$!#Nc%;O2S>NQ1UQ>;f=O2S>OQ><!s%$;!#NyI!#O#S!#Ny0!#N7+7!%TE%!$A{PH!sY&p+06Bp+06Dp+06K!#Mt9!#5,$!#;u~!#;u~!#;u^!#5CM!#4`%!sS$!/PG%!&X@$2!#5U/}!#5J<;@!#5?C!#4D~!#4DC=r!#=F@;zQ8|Q!#J36!t6:!#4OD!#40q>G!#40$P!#40~!#40C>LQ>M!#\Q%Gf6!#Mb%QO2Q>NQ!#3Q'1cf7!#@40000S>R!#3O4S>S!#3^t2!#3^~!#3^~!#3^L!#B7%VQ=^!s/$TQ=U!#|]~!#|]G!%2o'X!%2o%!s5,p+068!#L&~!#L&~!#L&~!#L&Y<=!#4Q,<=!#JsT<IO2Q<J!#Je71!%8<,!1y4%!x6~!x6U!{c&YQ=]!s/$WQ=X!#<W~!#<WDQ!#<Q::zQ=s!$QPZ6!#{`$!#If-2!s2-!&-C4!#{L_!#rME!$f,'S>T!sVA=x!#Y#/!#J-[>EQ=q!#s=^!#KR/!#I5&!#<#b!#;y'!#;p;UQ;]Q1Gf5f0!$:$&;]f7!s0+9O2Q>?Q>?Q;]!#H9h2!'ee+!#;M%!$Ku3!#;@9!$LP'p!$bg=!~?%!#Gn~!#Gn~!#Gn~!$H?-!$]84!#VE'>!#V1'O3S>U!~rA!$vO$2O2S>V!$\`?5!$]S$!#V--!$/H't!$/H0W!~zG!$']H!$tZ&>>!$#HI!$t&[!#I-B>=!#I-/S>X!#3q^;w!#3q^;x!#3q-!#Hv~!#HvD!#}k&6O2!$Z\$>;Q!#H9yOp!#H9R!#3w/!$Xi+!#H9~!#H9d\Q5B!s/$ZQ=[!+TX$!#4B~!#4B\!$j`7>U!$j?N>@!$j,1!#?[4!#bl%u!sO03Q!#3lk=y!',e$!#3lN!~7;!#@:G!%%_'!~a]wQ!#4,ax!#4,_y!#4,~!$4u8!zHD!$go&0!#46&1UQ>;Q1G!$h'$!s7$f:Q>Q!#c#'<!sK'f>O2Q!#V26!#4t\!$2h6!#4z/!$}t^!#5_'!#5+'=!#5+>!#4T$!#5+~!#5+B!%uP>Q!%_t,g03]>S>Y!%uP%E!%uP~!%uPZC!%uP1C!%uP1C!%uP1CO!%uPTC!%uP'C!%uP'CO!%uP,C!%uP->ZQ7jO2S>[O2Q1cQ>[!$Pw&!%co->YQ>ZQ7rO2S>!+Ko%>\!sO>{O2S>]!sO&]!sO>|O2S>!'3i%>^!sO>}O2S>_!sO&_!sO>~O2S>!'x>%>`!sO=80O2S>!,@{%>a!sO>1O2S>b!sO&b!$/|$!sO82O2S>c!sO&c!#|?$!sO83O2S>d!sO&d!sO>6O2S>e!sO&e!&Ew%!sO64!sR$1S>fO2S>g!sW&g!t$=4ZQ>fO1S>hO2S>i!sW&i!sW'!%ta>S>jeQ>jeg03^B!w9$IQ6=!'Sn$O2S>kQ5f!'S|%7jQ1]!%qD$!s=0r!s=9{!s=9|!s=9}!s=9~!s=880!s=91Q=JO4S>l!s@42Q=NO4S>m!s@43!s@&n!s@46Q2S!t35>f!sW&o!s@4h!s@&pQ5sQ>kO1S>q!~G=S>!}7$seQ>sQ<PQ1!$0t'_!~],E!~]+E!~]+E!~]/EO1O1S>tQ4[f0O6S>u!xl&uQ1KQ1~O1S>vO!'&E&2S>w!t4$!t:O>t!'$n&!t0%!'`#$Q>x!$+N%!t$'y!t$X\!s{%z!s{&z!s{2{!s{X]!s{%|!s{&|Q!uz1}!%qy$>~O2S?0O2!%}1$_KS?1!t',f0!&=#%2!tN/g03`cS?2!sN1S?3!t9%?3!t90eQ>weQ<PQ>yQ?0!t5%b5S?4!u0,!t5<cMS?5!sN1S?6!t5&6!vE0eQ>y!t5%{Q>~Q1vQ?4!v0,!t09Q?5!sI1S?7!t'&7!t'3{!t'%}Q5B!t'$1Q>t!s|;2!sB&S?8!su&8!v13}e!#>E,!xN2g03d_S?9!#>6%G!#>6~!#>6ZE!#>61E!#>61E!#>61E!#>6U!{D=!#>&&?:!~R%3S?;!w0&;!w00!|H3?9Q?:!~%-3S?<!s_&<!x`0!s_:\!sZ%!+O%%?=!sZG]!sZ%>!sZ&>!to1!#:7+S??eQ??eg03ed!xj&F!xj~!xj\D!xj2D!xj2D!xj2D!xjVD!xj+D!xj+D!#8C-D!#Cz,Q!#9|14[Q>v!s=6!+oT%2:!sB6\!s=9]!sp%!#:c,2S?@eQ?@Q<Pg03fmS?A!&HC%FQ?:Q5fg03h5S?BQ2rg03i;S?CQ!+rt$!&+Q$!2NN%?DO3S?EQ2uO4S?FO4S?GQ1UQ!su3Q!sp$Q?CQ!+rZ$57O3S?H!s^&IO4S?J!s^BuQ3?Q!t>%K!s^&!|L$M!s^B!+r;$lO3S?N!s^&OO4S?P!#92$?QO2S?R!&'X%!{Y$!,G;$5c!+1r$?S!,S9'GQ1aQ?SQ?DO2!&-2$?!&[97!#Z`-!#Zr$C!su'!t1&5c!+eF-?!+gE1!#y=}!#y@5!#g:0!s632Q>VO4O4S?U!#ryC!#ZNU!'\f-;HQ9FO3S?V!#ZQI!t$F!'db'!sr+90O8S?W!'g#[;SQ9C!sv-;YO8S?X!#XxM!']5-!z/&f1!&V^$!y',f2O2S?Y!y#%S?Z!y0&1UQ?Yf!}w$[!sd,!'EV%!y[&S?\!#X-9;!&2N'Q?Sf?p+06TO!t{%!#VJ~!#VJ?!s+$QQ9\!|1+!+JJ+c!+<A+?S!+<A$!}M+]O!+<A/!sc'!+<A-?!#RJ%?]!'`I%!sU'e!t:,!+<A,!sU%GQ?]!+<A3!sU+!+;w&?S!+<A1!sH5]Q5c!sH+?S!s:&1vQ9tQ9xQ9yQ9zQ9{Q9}Q9~Q:0Q:1Q!+8y1:3Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:<Q!+5z1:>Q:BQ:CQ:EQ:FQ:HQ:IQ:JQ:KQ!+2O1:MQ:OQ:PQ:QQ:RQ:SQ:TQ:UQ:VQ!+/x0Q:[Q:\Q:]Q:_Q:aQ:bQ:cQ:dQ:fQ:g!#5H<!#4j-!#4d-!#4R+!#a05!#hC2?!$Ld3!'w{$\O2O3Q!'yg$Q;:O2S?^!sc&?^!#hm+O3S?_!#58I!%mn2!$La0;C!%T4-!s2/!s$%S?`!$~7ZLQ=oO7S?a!#48C!s=9!'q>J?VQ;GQ!'pd,!t>Bg03jA!u@O=p!$@nATQ8|Q;W!#jB+!v1;VQ;U!$X6L!%1`1?D!%1`'!'Gu'8S?b!#i=U!#hwB?[Q!'lh-3Q5bO!'lh,2O2f4O2S?!~_,6LQ!%?,$G!sW%2|O2S?d!,kU+f7Q1GQ?d!&&q'!sQ+!#?U'!#8,&e!#i;E!#hu26X!&L_$f\Q3XO2f\p,1Sf]f;fbp+026O9S?!-$t$!#8Xd\!s+$]!s+$^!s+$_!s+$`pB21!'h#$!'hR$!'k`$!'hq$!'f'&!s2$:!s+$;!s+$!tX$3!tX$3!tX$!'e[&!s2$!t^$3!t^$3!t^$3!t^$3!t^$!'e3&!s2$F!s+$G!s+$H!s+$I!s+$J!s+$!#:>$!u&$!'d`&!s2$M!s+$N!s+$O!s+$!'dI%!s2$QQ?T!-::%!#Dj'9NQ?:Q7nO2S?g!#Dj1g!x;,O2eg03jeS?hQ?:Q?EO2eQ2rp-0g03kjS?i!#FC&FO3g03lGS?j!#Fd,g03mKS?k!sL-S?lO4Q!sv&lO2n010!s#$20101eQ?GeQ<PQ?JQ?R!#Fm+50!tn%58!$Am$!%=}~!%=}v!&Ac,!#EAK!#3:'4~O2O3S?m!$p`V=n!#CG-!sq$2!}K4!&BI1T!%CM~!%CM~!%CM~!%CMv!$jb$!%C:6!#9JN57!#9J5!$jbW!#o0&!+zx%57!#7{/!yG3GQ3!-n;$!-XI%!yQ~!yQM!#5?8sO2S?n!{e&!#5?&n!uW,O2e!#4B&H!#5:'Q!#55+IO3Q!#50/Q!#5'+IO3S?o!#5'+o!#5'5J!#5'$MQ?Q!#5',4!tZ+5!#<0,S?p!#T_H!#T/~!#T/2!#S`~;P!#R^2!#RY/!#QnZ;kQ!#QI'!#P|F53f7p+06S!#P|~!#P|FQ9]Q9aQ9cQ9dQ9fQ9hQ9jQ9kQ9mQ!+qO2!#Ne~!#Ne~!#Ne}!#Mk,!#LfD!#LGD!+=4,!#Hu~!#Hu,1O2Q!#Hd,!#GqTQ!#GL~!#GL~!#GL~!#GLDp!#GL9uO2S?q!#GL1q!#GL/!#8J&K!#936L!#93=LO3S?r!#93+r!#935M!#93$P!$B>%8gQ1GQ4m!#G0~!#G0|!,JB,;h!#@5O96Q;!%\p8!&m5+S!#F8~!#F8~!#F8~!#F8?!&lnJ!#KZ2l!#EJ`=j!#E<'4l!#E<?`!xJ~!xJQ!~|9kO2S?s!'O+$!~|+s!uL,!~|-N!~|7O!~|>OO3S?t!~|,t!~|6P!$$o-g03mh!sr/!$5x$!su$O2S?uQ?FQ7IQ?uQ?I!s/'L!s/'OQ5sQ?u!#y4+S?vO4S?weQ?wQ7DQ6=Q6=Q=7Q1vO2S?xQ5mO2S?yQ?y!t5$xQ5mp-0f0!sM+p-0f1g03o1S?z!,sh%5fQ1=Q5m!'Rl+!#|r$M!#|r~!#|rZK!#|r1K!#|r1K!#|r1KO!#|rTK!#|r'K!#|r'K!#|r-K!#|r,f1O2f0O2O1f!+j6$3b1si3c1kn200112U00012113b13ci3d1a!s?%3d!s?&2U12!%YK$dS?{Q5f!x#%Q5f!wz%!#|3$O4!+88+S?|!y:$y!sS7sQ4~O4Q4bO4S?}!sN=u!s{4~!s{?55!s{'@0!sN=kQ51!sN+1!sN@b!sN+2!{N$yO1S@3O3S@4O3S@5O3S@6O3S@7O3S@8g0406S@9Q5b!#6U3!#j~%!#6Z+!$mG[9!-Y\'!#6|@FQ61Q!,X:'!,X<>!#4P&!#fl$cQ5bQ2|O2!,XL+O2Q!}ADH!}A~!}A\F!}A2F!}A2F!}A2F!}AVF!}A+F!}A+F!}A/F!$L1-@:!,HE8O2S@;eQ!s&'7DQ?yQ?{Q?}Q@7g041VS@<!wI&6OQ!0Nz'9Xfw!'Z,%9XO2S@=!z9D!yzA2Q8|Q;!-`XC1!48F+3L!,^f,@>Q8!/HY,3!tb$?Q1q!$+F+6}!$+F0S@@Q8CQ!-N[&@A!sN'z!$+|-6{!s\3B!t8$!-Qx/@CQ33!sZ-q!sZ3D!#BL&CQ!-P{&@!sT+v!t>0w!sb3!s\%!-Ra%@G!sN'r!s\0s!s\3H!#C`BCQ!-PH&@I!sl'~!sz/70!sz3J!#D2&!#RL:!#D>-CQ!-Um&@!,nT&6n!u&0o!t-3L!#Dt<!/NA,!sz%MQ1m!sr-y!sr3N!#EP0!/OE,!sf%OQ1j!sf-u!sf3P!%/7%!#F%A!#6MU;!#e#&=lO3S@QQ8|Q!#jP'!#FYF?mQ;F!%v@%!s7$@Q!sr&R!#6tC!#F_$Q1!$?:&2Jf0!'/a$@S!&%~$4~O2S@T!#DP'@T!|x$!s1$S!sQ&U!#kb%!+@B%2sp!'iX~!'iXF!s+$!'b%%i3e!,`p'!#UC$ei3f!s9+!#UP$fi3g!s9+!+Zc$gi3h!s9'7!#T8$hi3i!s9+!+Z&$ii3j!s9+!+ZI$ji3k!s9+3!s9$kO:!#:Z>@!#fh%@V!+Y<-O2S@WeQ!s&'!#73+~Q@6Q@9Q51!#=w};O!zBH;O!#=wT1!#=w%1!#=wO@:!+T|8O2S@XeQ!s&'!vE+@0Q@5Q!#:M26!#:M'@=Q@>Q@?Q@@Q@AQ@BQ@CQ!#7A'@EQ@FQ@GQ!#69C@IQ!#5aO@KQ!#51=@MQ!#4[1@OQ!#4,}!#3w$!#qO25O2O3S@Y!#45M@Y!#45'!#4#U!#3u&55O2S@Z!#3u+Z!#3u$!#3j~!#3jepB213e!s+$f!s+$g!s+$h!s+$i!s+$jp!~gC@V!+MC-O2S@[eQ!s&'!{=,1Q@4!{=+p,!+d@&!{>&s!{>~!{>~!{>W!+d;B!$F7%`!#;e+!+dFQ;c!zD&;b!zD%!+d:~!+d:X!s+$!zCo!#6g%kO2S@\!+'i-O2S@]eQ!s&'!zN,2Q@3!zN5c!zN~!zN~!zN_!,v?C!zN$9G!zN\9!-B;$aQ9I!zN~!zN~!zNV@\!'}s-O2S@^eQ!s&'<K!zC%!'|M0g042aS@_!sw&@:!#YT%?|Q@8O3S@`O3S@aeQ@aQ5pQ5u!#YI%bQ@`!+;n$@bg043gS@cQ1Jg044nS@dQ4Z!s%Q>hO1S@eO1!s$?S@fQ65Q7IQ2rQ2u!s/365Q5sQ2r!#U`&S@gQ7IQ1?Q=7O1Q9PQ=7!,t\,@h!sD6w!+Sz$!s<'!sJ8t!sJ1!s<%84!s<87!%32$!s<&!#WJ0S@ig046BS@jQ2`Q=9Q>rQ6<Q!#Z1~!#Z1VG!#Z11G!#Z11G!#Z11GO!#Z1EO2Q?vO5O7Q!yy%kdQ@kg047Np,2fxQ1JQ@dQ@fQ@gQ@i!v;&?vp+06J!v=~!v=VH!v=2H!v=2H!v=2H!v=GS@lQ7J!#]I+H!#]I'H!#]I'H!#]I-H!#]I'Q2!-ma%6IQ2cg048YQ7lQ2dO1S@mQ7I!{'$R!-V&%!s4$=3!s/&<y!sF-]!sF+7RQ4^!s40_!s40`!s40a!s40b!s4+<z!s/&87!s/'4!sO,7V!s]/7W!s40X!s40Y!s40Z!s40!uK,7QQ7nQ7v!}N%=7Q<{!s@'!u|'<}!s`-!u;,<~!s/&=0!sF'k!s8'!vQ+2!sa-f!tQ0g!vv,!uV'=5Q5s!~a%3!s$aQ5sg049bS@nO1Q@eQ!%$/2jQ1!/?aR!s%-3=!#7%@!s$'S@oO1S@p!%%X5rQ!s=8{!s=9|!s=9}!s=9~!s=880!s=/!%&K'!%&:'!%&%7!vD%@o!uD%q!se,!%%}&>p!s\34[Q!sO-!$o03!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=87S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9!wR97!w697!w697!w697!w697!w697!w697!w6:c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=%!%21>!s$cQ7IQ?BQ?E!s/'H!s/'K!s/'NQ5sQ?B!#5p+Q5s!$$]%?BO2!#;s$?!+62%6=Q?yQ=7O2S@rQ5f!s4%Q@2Q87!uX%!s=01Q84!s=60Q7t!s=5?~!-jX+!sB4}Q7w!s=6|!sY-5sQ@r!#8/19S@sQ<N!#H}&pQ6=g04:hS@tQ5u!+D-$2S@uQ5fQ!s9,Q!s[$O4S@v!#H2%ug04<1!#AK+65!#AN%!#Di4@l!#B9%S@wQ!+E:&8Q@vO3dQ66g04=2S@xQ16f0O1Q16f1O1Q!+2Q%6f2O1f1f0!->@+4=PS@yf3f2O2Q!s/$!&/S$@z!#l^$!$?|%@y!0]n%!s/$0!+^k'6f3O1!sA$!,t]&@{Q@z!sB&4O1!t$$!sB&g04>:f2!tO%f0n20!$//&12!s-%0i3l2b!'gC$li3m2b!'g^$!,lc$WS@|Q!uR4@{pB113l!s+$mpB1!sO$}f0Q1<Q2bQ2hQ2`O1S@~!#w=%2!#LI%!uM$!sK%!uO$Q1<Q@~O2O3d!-Mt$3>f6f5f4f3f2Q9WQ@bQ@`!s+$!#Mg&!#|X$K!#|X~!#|XZI!s6,I!s61!#F6$!s6-O!s6'!#|XRI!#F5'I!#F5'I!#F5-IO1!#|X+A0f0O3i3n1l!xC$nf1Q@c!{\7wO7f0O6ON!/$0-g04>^SA1QA0g04?cQ@sO1SA2!{4$1UQ2qQ2FQ2rQ!4rV$4@gg04AoQ=9g04C7O2QA!$h~$2uO3SA!3P$'!/$5&M!/$54!tD%D:SA4!$6O%JQA0Q@sO4!/%f:K!#Hk%J!/%f3hQ9N!u2%E>!u2&5O2O1g04F@SA6QA0!s_$g04GG!sG&7O!//L&O!u2$!{m$1!08m1A1!zF&L!zF~!zF\J!zF2J!zF2J!zF2J!zFVJ!zF+J!zF+J!zF/J!zF08Q!yL0!xy5N!xy8Q!xt+KQA8!xt@!/Ew%6K!xt:8Q!xj%QA6QA8!sy&!x[9!/0sF!1B~%6!1B~86!1B~E6!1B~D!z'2N!z'~!z'\L!z'2L!z'2L!z'2L!z'VL!z'+L!z'+L!z'/L!z'09!z'CP!z'BMQA9!z'@!0D6%6M!z':9!z'/9!sy&!z'3!xJ0O!xJ~!xJ\M!xJ2M!xJ2M!xJ2M!xJVM!xJ+M!xJ+M!xJ/M!xJ0:QA2f1!xJ6f!#A~$!xP&Q!xPBNQA:!xP@O!xP&N!xP11!xP':!xP/:!sy&!xP1!#3MF!1H\%6!1H\86!1H\E6!1H\D!y{+Q!y{~!y{\O!y{2O!y{2O!y{2O!y{VO!y{+O!y{+O!y{/O!y{-QA2f3!yx86!yx-T!yxBQ!w:&R!w:~!w:\P!w:2P!w:2P!w:2P!w:VP!w:+P!w:+P!w:/P!~70;!}E@R!|6&Q!|614!}E';!}E/;!sP%!}E3!x>57!x>-U!x>BR!x>&S!x>~!x>\Q!x>2Q!x>2Q!x>2Q!x>VQ!x>+Q!x>+Q!x>/Q!x>0<!x>@!0S2%6!0S215!x>'<!x>/<!sP%!x>0!#6[F!1R,%6!1R,86!1R,E6Wf1O2SA=!#6^?!yl29!yl$!sZ3!yc0U!yc&V!yc~!yc\T!yc2T!yc2T!yc2T!ycVT!yc+T!yc+T!yc/T!yc0>!yc@V!xV&U!xV18!yc'>!yc/>!sP%!yc1!wb/V!wb&W!wb~!wb\U!wb2U!wb2U!wb2U!wbVU!wb+U!wb+U!wb/U!wb0?!wb@!0\l%6!0\l19!wb'?!wb/?!sP%!wb-!~EG!1Wv%6!1Wv86!1WvE6!1WvD!y5+X!y5&Y!y5~!y5\W!y52W!y52W!y52W!y5VW!y5+W!y5+W!y5/W!#B&-!y2?Z!x#&Y!x#1<!y2&!w-%Z!w-~!w-\X!w-2X!w-2X!w-2X!w-VX!w-+X!w-+X!w-/X!}=0@!|W/@!vu%!|W0!wJ9!0e]%6!0eF$SAA!wM+=Q2h!$$r$AB!sH,O4SAC!,:<'!s{/!sa3!x0+[!x0~!x0\Y!x02Y!x02Y!x02Y!x0VY!x0+Y!x0+Y!x0/Y!x00DQ@m!x0+D!w9%5sQ@nO1!x5D!/vA%6!/vA1>Q!x&%!/vA&!#57$ef0O1QACQ@|Q!#k|'eQAB!#kt&d!#kt2e!#kt'AB!#kt/!#6G&[!sM$dQ2ag04HJSAE!s7%O2dO3SAFQABO3Q9WQ1=QAB!sY$!u?9^!u?&!5U8$SA!sC+f@f0!s?,O4i3o1bpB013of1Q2ef0O6!s{;!1dp%6!1dp1?!#8p%!1dp&g04Hm!#9eC!0m8%6!0m886!0m8E6!0m8?SAHf@Q<P!|k1!u~-!t7&!5XR/!#ER&@!,9j$AIQ2oO3SAJ!tO1ffB!#La,!5Xs5SAKO2f0Q<PQAJQAK!wy&!sV%^!5%&$1=!su%f0!t3$!wJ%p+05GQAIf8Q2gQ5p!#m+$Q2gQ7I!tR$!51E'jO!5;Q$!s?4x!s?13l!s/'vQ5sQ2q!}0,SAL!#_%$O6!uV%f:f1g04IGf1QALQ2tQ66f0O5O2i3p2Hr!tr$p!v~$0!&#:%!#??$AHO2ei3q3Hms!{8$!-9~$>i3r4__rc!s4$!se%qi3s4Hinv!s4$s!-b;$n211100001012!#vX%!sF$>i3t3Hf!sa%t!sSEu2H!&Ek$u!sRC!y<%!sL'0!sL-122000i3v1!$F6$vi3w5Hacc!uQ%wi3x4Hac!uK%xi3y4Hsok!s4$yi3z3Hfb!s3$zi3{3Hv!s3%{i3|5Hpin!sk%|i3}4Hsc!$b1$}i3~3Hs!sx%~!tn$?!tn$_!u<A2_!sR$@!ubB@!s+$C!sLBC!s+$D!sLBDi403H!'Vb$40!v]7!sS,4!sY%E!sLA3E!uA$^!sLA2^!sR$F!srBF!s+$I!sLBI!s+$J!sLBJi412H7!u@$1!u`B!#~'$K!sxBK!u@$]!u`B!'Zm$L!srBL!s+$N!sLBN!s+$O!sLBO!s+$P!sLBP!tl$\!y7A2!']%$Q!sL?213Qi423AMSpB2142i433AMW!s3$3i443AMP!s3$4i453AMH!s3$5i463AMZ!s3$6i472A!sL%7i483AP!t$$48i493AP1!s3$9!s+-8!sR':3C96!s3$:i4;4C18!s`%;i4<4C1!$l/$4<i4=4C104!s4$=i4>5C59!-O2$4>i4?2_H!xi$!}`$46!v[+0!v[8Q!sL$5!sLH4!wOB!sL%3!sLH2!sL?2!sL'?i4@3SSZ!s3$@!t#Ci4A3SS!ut%A!sSEB3SS!yR$4B!sSEC3SSW!sS$C!sSED3SSS!sS$D!sSEE2TB!sR$E!sREF3RTC!sS$!#3w=i4G2S!zY%Gi4H4Hfl2!sZ$Hi4I4SL19!s4$!#4;'1!xb4i4J4Hfl1!sN$Ji4K4SL18!s4$K!y@A4Ji4L4SL1!#4M$L!t2=!sT'M4SL16!s4$M!uwA4Ji4N4SL15!s4$N!sTEO4SL!'h6$4!#3q'1!sT<P4SL!#97%P!sTEQ4SL!+v3$4Q!tXER4SL!+vp$4R!t&ES4SL!+wU$4S!t&ET3SL!xA%T!t%EU3SL!x8%U!sSEV3SL!x7%V!tUEW3SL!x6%W!sSEX3SL!x5%X!sSEY3SL!x4%Y!sSEZ3SL!x3%Z!sSE[3SL!x2%[!v+E\3SL!x1%\!t$E]3SL!s3%]!sSE^2SL!s2$!#?SA4!#52$!#>_+!|d9?i4_2M!#63$_!sxA3Qi4`2M!s~%`!sREa2M!#61$a!sREb2M!#60$b!sREc2M!#6/$c!sREd2MF!sR$d!sREe3Hfl!sS$e!sSEf3Hfs!sS$f!sSEg2Hz!sR$g!yP?!#?9$h3P3!yP%hi4i3P3!wn%i!x6A3Qi4j2P!s_%j!z^A3Qi4k3P!$kZ$4ki4l3P2!}D%l!uBEm3P2!}D%m!sSEn3P2!}D%n!tbEo3P2!}D%o!t$Ep3P2!ud%p!sSEq3P2!ve%q!tUEr3P!#;<%r!sSEs3P!#;3%s!sSEt2P!t#%t!u%Eu2P!#3s$u!sRC!sF?!yi%v4UIN!}A%vi4w4UPV!t&%wi4x4UHD!s4%xi4y4UST!uF%yi4z4UST!w'%zi4{3US!s3%{i4|3US!sN%|!$H4+!tX$7i4}5ub_S8i4~!s/$1i508ub_strm1i51!s2'8i526ub_hd2i536ub_pv2i546ub_inpn30!{R,7114}14~150151152153154i552UBpB2155i563AM!s3%6i573Kh!}W$57i583Kw!s3%8!|VD593Kwr!sS$9!sSE:3Kin!sS$:!sSE;3Khl!sS$;!sSE<3Kp!sS%<!sSE=3Kw!sS%=!x~D5>5Vwr!12:$5>i5?3Vti!s3$?i5@6Vinlen!s6$@i5A3Va!sC%Ai5B3Vn!s3%Bi5C3Vhw!s3$Ci5D3Vih!s3$Di5E3V!#Y9$5Ei5F3Vsl!s3$Fi5G5Vlo!#Vf$5Gi5H4V!#VK%5Hi5I7Vhshift!s7$Ii5J6Vhmas!sU%Ji5K3Vh!sq%Ki5L3Vh!sa%Li5M6Vw!sP+Mi5N3Vp!sP%Ni5O4Vwsz!s4$Oi5P3Vw!sA%Pi5Q3Vw!sk%Q!#seBfDQ2bf!0f`5f!0f]Bf!0fZ5SAM!#s\-e!tLG!#e/$`Q2aQ!#e&%`O2dO3Q1=e!tg5AF!s>-!#aQ1!6C$/!ss$5Q1W!ss$O!5bg%!tn2i5R4Lil!yY$5Ri5S4Lai!s4%Si5T4Ln!s4&Ti5U3L!w`&Ui5V3L!w$&Vi5W3LIN!s3$Wi5X5Lstrm!s5$Xi5Y3LHD!s3$Yi5Z3LPV!s3$Zi5[2LW!s2$[i5\2LS!s2$\i5]3Ls!{'%]i5^3Hge!{g$^i5_2HL!s2$_i5`2HK!s2$`i5a2HW!s2$ai5b3HRI!s3$!#ga$!s+$2Vi5c4reg!#33$co").
Qed.

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac hw_regs :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; repeat split; first [reg_goal HR Hfr | fr_weak Hfr]
  end.

(** high_water < curr: zero min(window_size - curr, WIN_INIT) bytes at curr; the call *)
Lemma hw_call1A : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_high_water s < ds_strstart s + ds_lookahead s ->
  let curr := ds_strstart s + ds_lookahead s in
  let init := if 258 <? ds_window_size s - curr then 258 else ds_window_size s - curr in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f___asan_memset) : word) m s6a_rom)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x9a8)) /\ getr R 2 = zw (sp + -320)
    /\ getr R 10 = zw (W + curr) /\ getr R 11 = zw 0 /\ getr R 12 = zw init
    /\ getr R 8 = zw init /\ getr R 9 = zw curr
    /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (S + 5952)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hlt Hc curr init. subst init curr. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
           else ds_window_size s - (ds_strstart s + ds_lookahead s))
    with (if ds_window_size s - (ds_strstart s + ds_lookahead s) <? 258
          then ds_window_size s - (ds_strstart s + ds_lookahead s) else 258)
    by (destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))),
                 (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258); lia).
  destruct (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
  - run_hw s [false; false; false; false; false; false; true; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; false; false; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
Qed.

(** curr <= high_water < curr + WIN_INIT: zero up to curr + WIN_INIT (at most to the window's end); the call *)
Lemma hw_call2A : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_strstart s + ds_lookahead s <= ds_high_water s ->
  ds_high_water s < ds_strstart s + ds_lookahead s + 258 ->
  let init := ds_strstart s + ds_lookahead s + 258 - ds_high_water s in
  let init := if ds_window_size s - ds_high_water s <? init then ds_window_size s - ds_high_water s else init in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f___asan_memset) : word) m s6a_rom)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x9f8)) /\ getr R 2 = zw (sp + -320)
    /\ getr R 10 = zw (W + ds_high_water s) /\ getr R 11 = zw 0 /\ getr R 12 = zw init
    /\ getr R 8 = zw init
    /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (S + 5952)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hlt Hc1 Hc2 init0 init. subst init init0. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
           then ds_window_size s - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
    with (if ds_strstart s + ds_lookahead s + 258 - ds_high_water s <? ds_window_size s - ds_high_water s
          then ds_strstart s + ds_lookahead s + 258 - ds_high_water s else ds_window_size s - ds_high_water s)
    by (destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)),
                 (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s));
        lia).
  destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s))
    as [I1|I1].
  - run_hw s [false; false; false; false; false; true; false; true; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; true; false; false; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
Qed.

(** curr + WIN_INIT <= high_water < window_size: nothing to zero *)
Lemma hw_skipA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_strstart s + ds_lookahead s + 258 <= ds_high_water s ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom)
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aF ()) [] "#9V}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005NS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006`g0088S1C!sQ$O1g009RS1D!s5&f1O3g00:oS1E!s9$f2O2g00<CS1F!t>+f5!sL$JHS1Gg00?TS1Hf4!ss$>5S1If4O1!s]$=YS1Jg00G]S1KQ1Kg01>0S1Lf5O1g01@dS1Mf5!sS&CMS1N!v[$1Q1;O1!uz%OO2Q1H!sK+A2g00B9S1PQ!sS&!s%/1!s+1!s//!s5+!s8%!wf&QO1S1RO1S1S!t?%!tE'T!s,%U!s</!s9%V!tG:1Q!sT7W!tu=!s/%T!sZ3!s^%Xg00CkS1Y!xYB3HFWO<g00EAS1ZQ1JQ1Y!sO$O2Q1J!s0$g00E\S1[!tX'!uq&\!s6$1!s%1!sB&]O1S1^O1S1_O1S1`O1S1aO2S1bO2S1c!wP$F9Q1PQ1VQ1WQ1XQ!txJQ!ts$g00G?S1dp,1SO2S1e!u/$Kp,1Sg00H:S1fO2Q1bO!z<%IB!t9\GQ1dg00JdS1gp,1pO1!v7$Q1KQ!s7'g00KlS1hQ1\Q!{~+O2S1iO2S1j!tU$S1k!tX$LI!uk]!tX%MPS1l!tX'S1m!t['!s:&Q!tD%n!us,NV!tAcO]S1o!tA,p!tA'!s:&Q!uq&D!uq-qO2S1r!tS,Pc!tScQlS1s!tS,t!tS's!wK+S2S1u!xe/T:!tCcUAS1v!sI$!tD%w!y#$KQ!s;+g00VFS1xg00WXS1yg00X6S1zg00YOS1{!v1'1S1|O2S1}O2S1~!tq,Zg!yI,!v`,!s,$g00\>!u7WS20O4!u<'!#3C-;O1S21O1S22O1S23O1S24!zq025!s[$!t`,!#4&42Q23!#3m'26O1S27O1S28O1S29O2S2:!uP$]E!uP<Q!to23!sH/O2S2;!s@$D!tT1!t0%<O1S2=O2S2>!t5$^\S2?!t8C!x<&`2S2@Q!w[/2A!sk$aMS2B!t}Idg00bcS2C!sn1DO2Q1GQ2DQ1[Q!#5q%:O1S2EO2S2FO2S2G!t9$d?S2H!t~FKQ2AQ!s}%}!s_$eX!s\7fBf@O4g00fnS2IQ1yQ1CfBO1!xD-3g00g!tA8fCfAO4Q!s^&xQ!z}$h^S2JfC!#5>$i!sd$j8!sd8DfB!sd,IfD!#4'$3g00kO!sW8EfC!t=4leS2KfE!t=%!u&0n=!sk8FfD!sk'g00oVS2LfFO1g0110S2M!z{23O1O2O3g011M!su8GfE!tb,DfG!zI03g012c!s^8HfF!uB3149S2NfH!uB%!sk05Q!sk8IfG!uB,16jfIO1Q2M!{a2!u:,8G!sm8JfH!z_019aS2OfJ!tW%GQ!s2%Q2E!#3{$1;!|?8fKfI!sm1<VS2PfK!#;9&!s2%Q1L!s9%!sq$?L!sq8LfJ!}-'Q1MfLO1!sT$BA!sT8MfK!{\+1LfMO1Q1MfM!zA'2g01CW!s`8NfL!u%1DmS2QfN!up+!s2$Q2F!t}&F!t}9OfM!sm1GbS2RfO!sm+!s2$!sm,I;!sm8PfN!sm-Q1HfP!sh'!s2%!~{-;O1S2SO2S2TO2O2Q!#4s8fQfO!vg+2@Q1{fQO1!s{$!#4_8fRfP!tR/2CQ1{fR!#4S$U!uD&U!u@&Q!#488fSfQ!#44+!tC$SO1O1!ss&!#Fg$2!{\%Q1z!s:-!v;$J!{R9TfR!w&1KgQ1{f!#GN$2V!ti&VQ!v-%g01MC!sn8UfS!sn1N[S2WfU!zd+!s2$Q1\O2O2fSQ!#KN&!t0$Z!}h/Q2JfW!y{'3!sC4K!sC'!tS'!sJ6N!sJ'D!sJ2g01P3S2X!v>&W!v^$1|!si/2WfWO1Q2W!t,7C!sB$!tI/!#4Q'W!v,/O3O2!s$'g01QAS2YQ1>!s%$Zg01Q[S2ZQ1Pp,3RNGg01RcS2[p,2fxf[g01SdS2\Q1<!#>$,!#LW-!#L{7!s+/7O1S2]O1S2^!x7%_!#>Z+`O!#K`62ag01TGS2bO3S2cfZg01TcS2dO5Q!th'0Q!tc6!#Lo11Q!t/;eQ!t&%ffZQ2dO5!yE%2IQ1=g01V6S2g!t0&5Q1\!sS&h!v^$W7S2iQ1K!#Lf%1X;S2j!tI1!s%%4O1S2kO1S2l!tC%mO1S2n!s2%oO2O1S2pO3S2qQ16Q15O1S2r!y-%XYS2sg01Y9S2tf0g01Z@S2u!tN$[TS2vO3S2w!t~%Q2gf2f1O2S2xQ2gf]f1O2O3!#U$$i201rpB1120O2O2i211RpB0121O2f0!{P3Y!{P?Z!{PFZ!{P9Q!{K+ZO!{K8Z!{K>Z!{K;Z!{K;!u36[!u3F[!u3C[!u39[!u3>[!u3;[!u39Q!}Q-Q!}L-!{]+_Q2cf^Q!{q3f!s:&!{-&qQ2rQ!y7,!y-$a!y-/!y%,!x|;Kf]!vRF^!vRC^!vR9^!vR>^!vR;^!vR:!te5_!teC_!te9_!te>_!te;_!te7!x7DcQ2cfb!x76b!x7Ce!x7QNfa!v+Cb!v+9b!v+>b!v+;b!v+8!t?2c!t?9c!t?>c!t?;c!t?5!wCDgQ2cff!wC6f!wCCi!wCG!u^+e!u^9f!u^>f!u^;f!u^6!s{/g!s{>g!s{;g!s{3!vYDkQ2cfj!vY6j!vYCm!zvJ2Wfi!uB>j!uB;j!uB4!s]/k!s];k!s]1!uwDoQ2cfn!uw6n!uwCq!}oKCfm!t|;n!t|1g01\4!#[8Ep,3HD2p,3PV2p,3HAMO:Q1ZQ1eQ!#GM%Kp,1S!#Zk3!#ic44O1S2yO1S2zO1S2{!#@]$|!#B=0}O2S2~!#L9,1Q!sU$30O1S31O2S32O2S33Q!#Lx+!#di'S3!#I2'jQ!sN%5!s7$m!s='n!s=&6!s7$p!s='r!s=&7!s7$t!uP+!#a7'!uU4]O1S38!u+&39O1S3:O2S3;!sp&!#`w'~!s7&=!s{-K!#^98!s%e2<O1!s$YS3>O1!teU1!s%@`!tFE!s$1S3?!s,%@O2!t[:!yh+8O1S3AO1S3B!sm5CO2!#m~%S3D!#n%&!wP&EO2S3F!#9U$S3G!s,%H!s,%I!s,%J!|l$,3HUBg01]MS3!{K$!|-+O3Q!s82!~[DuQ2cft!~[6t!~[Cw!~[Ig01^]S3L!}D+!v?$MO2S3NQ1dO3!#n,$!#o;$!s2%!{E+O2!#3-%3L!{Y,!sb%O!sb%!sE,!#k^'\O2S3P!sE3l!sE0Q!tH&wf{Q!#wI,p+01BO3!#PT$_=S3R!sA0C!#7_+=Q2g!s9$!#Mi&!#fP%2bO3S3SO2Q2i!#wa$`SS3T!#4<4!yF$2yO1S3!#uW'S3VO2S3W!#3m/!#sd%3XO2S3YO2S3ZQ3@O2S3[O1S3\!tbA2Q1^O1S3!~v$^!tm&_!tm'!tb1!sK%`O1S3aO1S3bO2S3cO1S3!vi'!t07_O1S3!#Q4%3f!t$0!#4%$gO1S3h!#@VHp+01EQ2cp+01D!zS5!s=,!zV=p+01G!zYD!xH2E!vd5FQ2hO2Q2p!sA8!uu'2!vR$i!uu&j!uu%3WO1S3k!s_A!w]$l!s_&m!s_&@O1S3n!s_@11!tC&oO1S3p!sg&q!xA9!#5G$2kO1S3rO1S3s!z$'tO2S3uO1S3v!tvAlO1S3w!t5&x!t5?!{=,{O1S3y!#5S2zO2O1S3{!t>@!tu%|!t>&}!t>&\O1S3~!twAzO1S40!s_%41!tw32mO1S42O2S43O1S44!w'A2Q1RO1S45O1S46!s{&7!s{'Q!~0645!u\$48O1S49O2S4:Q!}f$4;!}f%4<O1S4=!tFASO1S4>!t>&?!t>$p,1S!#Db-!t}:1Q1QO1S4@O1S4AO1S4B!sm&C!~M:U!u#%DO1S4E!wb$4F!~G2!z61!t&%GO1S4H!t&&I!w-4!sz$J!su%K!#Wk-O!#R<1!t2'GQ3SO2Q!#4x6GQ3_O2Q!#4-3GQ3fO2Q!#3\NI!#3\%H!#3\8H!#3\EK!#3\@!s>%!#;=%!tx'H!#3L<IQ3jO2Q!#3-6IQ!~p$!~h7IQ!~J$!}l7IQ!}V$!|o7IQ!|Y$!|Q7IQ!|;$!{w7IQ!{Y$!zr7IQ!z\BIQ!z6$!yh4IQ!yJ$!y1IJ!vA=J!vA=J!vA=J!vA=J!vA=J!vA=J!vA=J!vACJ!vA:J!vA=!si3K!|J=K!|J:K!|JUM!|J&L!|J9L!|JFO!|JVL!xl=M!xl=M!xl=M!xl=M!xl=M!xl=M!xl=M!xlCM!xl:M!xlMN!u|=N!u|=N!u|=N!u|=N!u|=N!u|=N!u|CN!u|:N!u|;!sg3O!{h=O!{h:O!{hUQ!{h&P!{h9P!{hFS!{hVP!xO=Q!xO=Q!xO=Q!xO=Q!xO=Q!xO=Q!xOCQ!xO:Q!xOKR!u_=R!u_=R!u_=R!u_=R!u_=R!u_CR!u_:R!u_9!se3S!{-=S!{-:S!{-UU!{-&T!{-9T!{-FW!{-VT!x2=U!x2=U!x2=U!x2=U!x2=U!x2CU!x2:U!x2IV!uB=V!uB=V!uB=V!uB=V!uBCV!uB:V!uB7!sc3W!zL=W!zL:W!zLUY!zL&X!zL9X!zLF[!zLVX!wm=Y!wm=Y!wm=Y!wm=Y!wmCY!wm:Y!wmGZ!t}=Z!t}=Z!t}=Z!t}CZ!t}:Z!t}5!sa3[!yj=[!yj:[!yjU]!yj&\!yj9\!yjF_!yjV\!wP=]!wP=]!wP=]!wPC]!wP:]!wPE^!t`=^!t`=^!t`C^!t`:^!t`3!s_3_!y0=_!y0:_!y0Ua!y0&`!y09`!y0Fc!y0V`!w3=a!w3=a!w3Ca!w3:a!w3Cb!tC=b!tCCb!tC:b!tC1!s]3c!xN=c!xN:c!xNUe!xN&d!xN9d!xNFg!xNVd!vn=e!vnCe!vn:e!vnAf!s~Cf!s~:f!s~/!s[3g!wl=g!wl:g!wlUi!wl&h!wl9h!wlFk!wlVh!vQCi!vQ:i!vQ?j!s[:j!s[,!sY3k!w+=k!w+:k!w+Um!w+&l!w+9l!w+Fo!w+Vl!v-:m!v-=n!v-=n!v-:n!v-2!s]2o!sx=o!sx:o!sx/!v~F21!v~%20!v~8!s=&!v~@23!#|,G!tp&21!uK<22!uK922!uK0!s[23!s[:3!s[,!u~G5!u~&4!u~94!u~F7!u~P5!u-:6!u-,!tG%!$wUT!sm$!t2$O;!#~@$a0S4L!$gs-!t~$p!$&>-!s[$O9!sV%b5S4M!t;&!t,/+027!u{$g01cIS4N!tc-2ds!sF0d\S4O!s8$Q2!sr%Q1YO2S4PQ1Y!xk%!sF&p,1SQ1f!s:0!$3;'!$Kz'!s?+l!s?;!$%o'q!s?2!$3&'u!s?$g01e`S4Qg01fg!vu3dsO4S4R!w:&!uG$!ss$1=g01h9S4S!wu$A!sG%f0O1g01hRS4TQ1@O1S4UO3O1S4VQ!sP++029f1O1Q!sB%!y7%i221x!y<$2!w|,7!$Y=$!s$3!{#G:!{#&9!{#99!{#F<!{#D!y[59!y[48!y[$Q!yV;:!tR%!yQ7!sA'!w}$:Q!y?4:!y?6:!y?;:!y?;:!y?;:!y?4Q4QQ!xy/:!xy'Q!xM2<!xM4!xH3:!xH:!vH>;!vH=;!vH/;!vH5;!vH6;!vH;;!vH;;!vH;;!vHD;!vH;=!vHD;!vH7!{hG>!{h&=!{h9=!{hF@!{hE!ws:=!ws=>!ws/>!ws5>!ws6>!ws;>!ws;>!ws;>!wsD>!ws;@!wsD>!ws8!v#:?!v#/?!v#5?!v#6?!v#;?!v#;?!v#;?!v#D?!v#;A!v#D?!v#5!zrGB!zr&A!zr9A!zrFD!zrE!wR6A!wR/B!wR5B!wR6B!wR;B!wR;B!wR;B!wRDB!wR;D!wRDB!wR6!tH+C!ub5C!ub6C!ub;C!ub;C!ub;C!ubDC!ub;E!ubDC!ub3!z4GF!z4&E!z49E!z4FH!z4E!us$E!w55F!w56F!w5;F!w5;F!w5;F!w5DF!w5;H!w5DF!w54!tF+G!uM6G!uM;G!uM;G!uM;G!uMDG!uM;I!uMDG!uM1!yZGJ!yZ&I!yZ9I!yZFL!yZJI!vx6J!vx;J!vx;J!vx;J!vxDJ!vx;L!vxDJ!vx2!tD+K!u7;K!u7;K!u7;K!u7DK!u7;M!u7DK!u7/!y/GN!y/&M!y/9M!y/FP!y/JM!vb;N!vb;N!vb;N!vbDN!vb;P!vbDN!vb0!tB+O!tt;O!tt;O!ttDO!tt;Q!ttDO!tt,!xVGR!xV&Q!xV9Q!xVFT!xVJQ!vG;R!vG;R!vGDR!vG;T!vGDR!vG-!t@+S!tY;S!tYDS!tY;U!tYDS!tY'!wxGV!wx&U!wx9U!wxFX!wxJU!v+;V!v+DV!v+;X!v+DV!v++!t>+W!t>DW!t>;Y!t>DW!t>%!wBGZ!wB&Y!wB9Y!wBF\!wBJY!uiDZ!ui;\!uiDZ!ui&1Zg01i4S4W!$\%&2[g01jI!#K1%dsO2S4XO3Q!sH2kaS4Yp!#nz&!vXF^!vX&]!vX9]!vXF`!vXBI!ts/]Q!u,3^Q!u$-!uo$m9S4!t|$+02_!%2O&Q!%2J'!%4u&S4[O2S4\g01n;S4]Q!s%7g01nZS4!%5W$4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eQ3WO5!x@$!tM>!tS&^!tS'f!s/$2S4gQ4e!$]I63AO1S4h!sT%i!sR%j!t6B!sN$!sP$k!s|1!t=$2S4l!twH!$m2,2S4m!to8!$_4'|O1S4n!sW+1S4oO2S4p!v1I1Q19!s^'q!t@'r!u32q!s=%s!sy?22!sK%t!t|:3o!t5'u!sO%v!toI_!v%/w!t'4!$]6$x!sE%y!syB3a!so'zQ4e!z|$!vCJ!$v3&!sf'{Q4eQ43!t>C9!sV'|!sV$<!t=H4G!t8/}!ui%!${d+!sR'!$e'$:!sR/~!t-IA!wN$50!s]&51!t1$!$|l'!v1HS!tF'S52O2S53!tu&!$d%/50O1S54O2S55!$ct$56!$ct$57!|XC!%k5$58O2S59Q4eQ55!w4Cy!uG':!t[,43!tG&!$e=%5!wJ@!y_&5=Q4eQ3[!}cIr!wI-5>!s`$g!|8@n!sQ%?!sQ$c!t^@!|:%5@!uG+!vy$!uH%A!uH&B!sh@!#4#$5C!z?$:O5g01o9S5DO2!s$G!#:&Fb!#:&%a!#:&8a!#:&Ed!#:&A1!uT,aQ4\Q!#8B6bQ!#7q$!#7K3bQ!#74$!#6{3bQ!#6Z$!#6&3bQ!#5Y$!#5H3bQ!#56$!#4k3bQ!#4J$!#413bQ!#3r:bQ!#3L9bQ!#359bQ!~l%!~F4bQ!}zAbQ!}V%!}+4bQ!|j:bQ!|S%!|=4bQ!|':bQ!{b:bQ!{P:bQ!{>%!{#4bQ!zm,Q!zhL!sh/c!xz;c!xz;c!xz;c!xz;c!xz;c!xz;c!xz<c!xz;c!xz;c!xz;c!xzBc!xz;c!xz;c!xz;c!xz;c!xz;c!xz;c!xz;c!xzU!#4bFf!#4b%e!#4b8e!#4bEh!#K@D!u;'e!zM;f!zM;f!zM;f!zM;f!zM;f!zM;f!zM<f!zM;f!zM;f!zM;f!zMBf!zM;f!zM;f!zM;f!zM;f!zM;f!zM;f!zM;f!zMV!sf/g!x_;g!x_;g!x_;g!x_;g!x_;g!x_<g!x_;g!x_;g!x_;g!x_Bg!x_;g!x_;g!x_;g!x_;g!x_;g!x_;g!x_;g!x_S!#4+Fj!#4+%i!#4+8i!#4+El!#4+Li!z2;j!z2;j!z2;j!z2;j!z2;j!z2<j!z2;j!z2;j!z2;j!z2Bj!z2;j!z2;j!z2;j!z2;j!z2;j!z2;j!z2;j!z2T!sd/k!xD;k!xD;k!xD;k!xD;k!xD<k!xD;k!xD;k!xD;k!xDBk!xD;k!xD;k!xD;k!xD;k!xD;k!xD;k!xD;k!xDQ!#3NFn!#3N%m!#3N8m!#3ND30!#3NLm!yo;n!yo;n!yo;n!yo;n!yo<n!yo;n!yo;n!yo;n!yoBn!yo;n!yo;n!yo;n!yo;n!yo;n!yo;n!yo;n!yoR!sb/o!x%;o!x%;o!x%;o!x%<o!x%;o!x%;o!x%;o!x%Bo!x%;o!x%;o!x%;o!x%;o!x%;o!x%;o!x%;o!x%O!~pF32!~p%31!~p8!s=&!~pA4!~pL31!yT:32!yT:32!yT:32!yT;32!yT:32!yT:32!yT:32!yTA32!yT:32!yT:32!yT:32!yT:32!yT:32!yT:32!yT:32!yTP!s`/3!wf;3!wf;3!wf<3!wf;3!wf;3!wf;3!wfB3!wf;3!wf;3!wf;3!wf;3!wf;3!wf;3!wf;3!wfM!~:G6!~:&5!~:95!~:F8!~:M5!y9;6!y9;6!y9<6!y9;6!y9;6!y9;6!y9B6!y9;6!y9;6!y9;6!y9;6!y9;6!y9;6!y9;6!y9N!s^/7!wK;7!wK<7!wK;7!wK;7!wK;7!wKB7!wK;7!wK;7!wK;7!wK;7!wK;7!wK;7!wK;7!wKK!}\G!$ai%3!$ai83!$aiE3<!}\M9!xv;:!xv<:!xv;:!xv;:!xv;:!xvB:!xv;:!xv;:!xv;:!xv;:!xv;:!xv;:!xv;:!xvL!s\/;!w0<;!w0;;!w0;;!w0;;!w0B;!w0;;!w0;;!w0;;!w0;;!w0;;!w0;;!w0;;!w0I!|~G!$c#%3!$c#83!$c#E3@!|~M=!x[<>!x[;>!x[;>!x[;>!x[B>!x[;>!x[;>!x[;>!x[;>!x[;>!x[;>!x[;>!x[J!sZ/?!vl;?!vl;?!vl;?!vlB?!vl;?!vl;?!vl;?!vl;?!vl;?!vl;?!vl;?!vlG!|GG!$dT%3!$dT83!$dTE3D!|GMA!x?;B!x?;B!x?;B!x?BB!x?;B!x?;B!x?;B!x?;B!x?;B!x?;B!x?;B!x?H!sX/C!vQ;C!vQ;C!vQBC!vQ;C!vQ;C!vQ;C!vQ;C!vQ;C!vQ;C!vQ;C!vQE!{hG!$f0%3!$f083!$f0E3H!{hME!w|;F!w|;F!w|BF!w|;F!w|;F!w|;F!w|;F!w|;F!w|;F!w|;F!w|F!sV/G!v6;G!v6BG!v6;G!v6;G!v6;G!v6;G!v6;G!v6;G!v6;G!v6C!{2G!$g`%3!$g`83!$g`E3L!{2MI!wa;J!waBJ!wa;J!wa;J!wa;J!wa;J!wa;J!wa;J!wa;J!waD!sT/K!usBK!us;K!us;K!us;K!us;K!us;K!us;K!us;K!usA!zTG!$i,%3!$i,83!$i,E3P!zTMM!wFBN!wF;N!wF;N!wF;N!wF;N!wF;N!wF;N!wF;N!wFB!sR/O!uQ;O!uQ;O!uQ;O!uQ;O!uQ;O!uQ;O!uQ;O!uQ?!yoG!$jF%3!$jF83!$jFE3T!yoMQ!v|;R!v|;R!v|;R!v|;R!v|;R!v|;R!v|;R!v|@!sP/S!u6;S!u6;S!u6;S!u6;S!u6;S!u6;S!u6=!y2G!$kX%3!$kX83!$kXE3X!y2MU!va;V!va;V!va;V!va;V!va;V!va;V!va>!sN/W!ts;W!ts;W!ts;W!ts;W!ts;W!ts;!xTG!$lj%3!$lj83!$ljE3\!xTMY!vF;Z!vF;Z!vF;Z!vF;Z!vF;Z!vF<!sL/[!tX;[!tX;[!tX;[!tX;[!tX9!wvG!$n0%3!$n083!$n0E3`!wvM]!v';^!v';^!v';^!v';^!v':!sJ/_!t=;_!t=;_!t=;_!t=7!w@G!$_F%3!$_F83!$_FE3d!w@Ma!uh;!$Zf:3!$Zf:3!$Zf7!sH0!$Uf:3!$Uf:3!$Uf5!vbG!$UF%3!$UF83!$UFE3!$UFL3e!uM;!$Pf:3!$Pf5!sF0!$Kf:3!$Kf3!v+G!$KF%3!$KF83!$KFE3!$KFL3i!u2;!$Ff3!sD0!$Af1!uNG!$AF%3!$AF83!$AFE4!$AFL3m!to2!u3/o!$kJ-39O1S5EO2S5FQ4!$nX&3u!$l6%G!$l6%H!u^K4!$84%4!$8484!$84E4!$84Ap+01A!uE+41Q!u0%!tr&g01oU!%%p%!%doL!&pg%4HSHW!&pb$p,6HLFim!t`$3!uP$!t<$O@g020kp!%^D/!s}&sp!sS$O6Q1Zg022>S5I!uG$O1!s8%3US5J!s8051S5K!u@&4p!%A,%!v<$!s=,!%;;/!sB4l!sB>!%1I,!sB4!%,I,!sB$1y!s%$J!'Qc+f1O2S5L!&p2$!'3^$Q1~O2S5M!&h|$f2O2S5Ng026>S5O!t&&9f4f3O4!x,+!s++i234len'!xA$3i242P!s2%4!v&%7JS5P!v&,2!%gg$!sC&8ZS5Q!v,5!&jb%Q1}O2S5RQ!sJ%5!u;,Q1}!ya'O2!s$3!{7G7!{7&6!{796!{7F9!}oD!y>%6!y+$Q!y9%7!s3&!wy'7!y497!y4>7!y4>7!y4>7!y4;5LQ5MQ5NQ!x[+<!x[;!xS%!xM+Q!xH+7!xH0!ww&!%lm2!x8+8!x8K!vV+8!vV28!vV98!vV>8!vV>8!vV>8!vVM=!vVT8!vV78!vV;9!vVH!{fG;!{f&:!{f9:!{fF=!{fE!x%$:!x%2;!x%9;!x%>;!x%>;!x%>;!x%M@!x%T;!x%7;!x%;<!x%I!u4/<!vG9<!vG><!vG><!vG><!vGMA!vGT<!vG7<!vG;=!vGF!{HG?!{H&>!{H9>!{HFA!{HE!v_'>!wr9?!wr>?!wr>?!wr>?!wrMD!wrT?!wr7?!wr;@!wrG!u2/@!v->@!v->@!v->@!v-ME!v-T@!v-7@!v-;A!v-D!zxGC!zx&B!zx9B!zxFE!zxMB!wY>C!wY>C!wY>C!wYMH!wYTC!wY7C!wY;D!wYE!u0/D!uh>D!uh>D!uhMI!uhTD!uh7D!uh;E!uhB!zAGG!zA&F!zA9F!zAFI!zAMF!w;>G!w;>G!w;ML!w;TG!w;7G!w;;H!w;C!u-/H!uJ>H!uJMM!uJTH!uJ7H!uJ;I!uJ@!y]GK!y]&J!y]9J!y]FM!y]MJ!vu>K!vuMP!vuTK!vu7K!vu;L!vuA!u+/L!u+MQ!u+TL!u+7L!u+;M!u+>!xyGO!xy&N!xy9N!xyFQ!xyMN!vWMT!vWTO!vW7O!vW;P!vW>!#]'$g029n!#\i9O5!#Xw$;BS5S!#E:&2S5T!tH$S!tC02S5U!s='l!s=0V!s='!|--2S5W!s='!vJ-2S5X!s='!u-/!zW$1JQ1Kg02<SQ1Y!'I1'Q3EO2O2S5YO2S5ZO2S5[O2S5\O2S5]!y3GT!y3&S!y39S!y3FV!y3ETQ5]!uQ$UQ5\!teGX!te&W!te9W!teFZ!teE!t\$1ZQ5VQ5[!teG\!te&[!te9[!teF^!teE!t\$1ZQ5WQ5Z!teG`!te&_!te9_!teFb!teE!t\$1ZQ5XQ5Y!teGd!te&c!te9c!teFf!teEXQ5Yg02=f!&G@1!$ZX$!~7$+04dg02?4S5^g02?OS5_!sTAO8!~[%@ZS5`!#4'%e!sD,4!sD%AeS5a!sD<BnS5b!sD<D7S5c!sD'!~f+!#42%1SQ1{!sU%1O6g02EBS5d!sr,2zp!sG-4!#:`&p+02\O3O9!#l<+!%g482Q!%g+/5eO2S5fQ4eQ1H!s|'5g02FK!vE3f!vE/eQ5^Q!vi5!sJ1!vi$Q!vd+f!s?,!#7j$a!s?;b!s?;!vU'f!vU<eO1O6Q!vP+f!vP/e!vP3]!vP1fQ55!v$$I!sT'5g02GZ!u\3g!u\/f!v$9!sJ1!v$2g!s?,!v$1!s?4b!s?;!v$'g!v$<f!v$1g!v$/f!v$3^!v$1gQ3uQ4aQ1L!sT'5g02H!|w4h!u\/g!v$9!sJ1!v$2h!s?,!v$1!s?4b!s?;!v$'h!v$<g!v$1h!v$/g!v$3_!v$1hQ3W!v$$M!sT'5g02J3!u\3i!u\/h!v$9!sJ1!v$2i!s?,!v$1!s?4b!s?;!v$'i!v$<h!v$1i!v$/h!v$3`!v$1iQ4:!|+$!#A4%!v#$K=S5gg02LHQ3Cp!#xt8O6S5hQ4^Q4]Q4^O1g02MTS5i!#DL%1dQ1dO4S5jg02N4!+G^/3C!#yvA!+G^%5kg02O>S5lg02OiS5m!t>-O!'``'!+=%&S5ng02PAS5og02PfS5pQ1yQ5mg02QES5qQ1Gg02QeS5rQ4^Q1dg02RGS5s!u#%O2S5t!t,'!s}'Q!sD&!t3,uO<g02RaS5vg02SAS5w!ut$SmS5xQ!s3&TMS5yQ1y!s3%kS5z!s3'UIS5{g02UmS5|!s;'VXS5}g02W7S5~Q5~g02WWS60g02X7S61Q1yg02XbS62!tz+63g02YES64Q!s<&!tr+65O4g02YlS66O7g02ZLQ!t;&Q60O2S6!s;$nf0f2Q5sQ2sg02[`S68O2S69Q2I!s9%\@f0f2O2Q68O3dg02\l!tM%f1O3O4S6:i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q5nf0i287__arith!s<$8O4Q5lQ5m!wB+4d!xL&!+KS&N!'n=$6;O2S6<Q5oQ!xJ'Q!xE$Q5r!x#5uQ4dQ6;!x0&!sb%=O<Q5v!wl$Q!wt&Q!wo&Q!wj&Q5{!vK+5}Q!wV$Q60Q!wL$Q65Q!w7+!sy%>O4Q66O7Q67Q6:!v#%!us%!uj&6<f0!u_,m!|?-]KS6?g02]kS6@!|G%O2S6AQ5hO2S6BO2e!x,$^KS6Cg02_RS6DQ6AQ4^Q5hQ5jO4S6EQ!s:&!uv&!s?+FO2Q5gQ!}\&_Q5jQ5k!w0'^Q4_!|Q,\O2S6G!vv:^Q1dQ5tQ4_Q1\!{v'!sX$H!vld3!vl,!sy%I!vlDG!vl/!uC%_!yH,\!w\&J!uC:!u:$6H!y1&!x~fI!u8$!xsEJ!xs2_Q!xN$S6KO7Q6CQ!x6,_!x1,L!x1,!|%'!x62!s=+!|@2!vk$M!|8M!v6&!|,j!x4EM!v,-!uy+FQ6LO2g02_nS6Ng02aBS6OQ1JQ2~!#:@+!+`~$jp,1SO2O2S6Pf0!s\$a\S6QQ6PO1Q6NQ!s_%1K!&p;'3CO2S6R!s-&S!sw4Q6R!sv%T!#5J$QQ6T!sq/6S!tA%!t^&!sT'Uf4!sT&U!sT,!'|B$JQ3!&#a$!#UJ+!'yep!s%426!#I}+!s$YS6!&?8+O2Q3<!u\%Wf<!u\&W!u\0p!+#4&!u\/6V!#Xn'O2Q37!si%XfA!si&X!si0!+da$n!si5l!si,6!si%YfF!si&Y!si/3!+M4$j!si5!xQ,35!si%ZfK!si&Z!tT0e!xE&!si2!xa%S6[Q33!sg%\fP!sg&\O1g02c2!#S0$!#@bEp,2HF!&xa%2dLS6]!#Sk&=Q2M!y3O!+op0!'m7$!s$ES6^Q2=O2O3S6_Q1ZQ!tO'g02eNS6`Q2=O1S6aQ2MQ6`Q6^O1Q6a!sW%b!sW/Q!|V%3S6c!s=/p,1SQ2}O3S6d!sU0!#``/S6e!sC1!&KR-S6f!sC1!&Fu-S6g!sC1!#_U&3:O3S6hQ1ZQ5R!sF-!#af5S6i!wG%f`S6j!u-4k!t/$j!u-9l!sC1!u-1m!sC1!u-1n!sC1!u-1o!u-'j!u-@p!ur05B!#53$Q3TQ2MQ2~!#D/-q!$E6$6rQ5AO2!s@,O3S6s!va1!&6v$!u^'!s]%t!{m$!t-01j!t-/!$F>%6vQ6t!t-3w!t-7l!t-0x!t-6n!t-/y!sO&zQ6x!t-3{!t-7o!t-0|!t-6r!t-/}!sO&~Q6|!t-270!t'4s!t'/71!t'53;!t'-72!sO&3Q71!t'34O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7F!#4d$6_Q7F!#`\E59!#`\$58!#`\7!s=&!#`\?5;!#`\C!t\%1ZQ6bQ7E!teG=!te&<!te9<!teF?!teE!t\$1ZQ6cQ7!$N5F5A!te&@!te9@!teFC!teE!t\$1ZQ6dQ7C!teG!+-P%5!+-P85!+-PE5!+-PD!t\%1ZQ6eQ7B!teG!'{Y%5!'{Y85!'{YE5K!teE!t\$1ZQ6fQ7A!teG!'st%5!'st85!'stE5O!teE!t\$1ZQ6gQ7@!teG!'lq%5!'lq85!'lqE5S!teE!t\$1ZQ6hQ7?!teG!'fP%5!'fP85!'fPE5W!teE!t\$1ZQ6iQ7>!teG!'`i%5!'`i85!'`iE5[!teE!t\$1ZQ6kQ7=!teG!'[d%5!'[d85!'[dE5_!teE!t\$1ZQ6lQ7<!teG!'WA%5!'WA85!'WAE5c!teE!t\$1ZQ6mQ7;!teG!'SX%5!'SX85!'SXE5g!teE!t\$1ZQ6nQ7:!teG!'PQ%5!'PQ85!'PQE5k!teE!t\$1ZQ6oQ79!teG!'N2%5!'N285!'N2E5o!teE!t\$1ZQ6pQ78!teF6!'Kq%6!'Kq86!'KqE6!'KqD!t\%1ZQ6sQ77!teG!'JX%6!'JX86!'JXE6!'JXD!t\%1ZQ6wQ76!teG!#BN%6!#BN86!#BNE6!#BNE!t\$1ZQ6{Q75!teG!#BN%6!#BN86!#BNE6!#BNE!t\$1ZQ70Q74!teG!#BN%6!#BN86!#BNE6!#BND!t\$g02h;S7Gg02h\S7Hg02idS7IQ1Pp+06Bg02jjS7J!sy$g02knS7K!#kW$lKS7LQ1yp,1SQ!s0&2sp!s1%!#Mj+!s5&l!s51o!s51s!s51!#Og'!s6&!%:u&!s6'D!s62I!vS$!s6,H!s62L!s62M!s6'5vQ1yO1O3!s$;g02lkS7M!s0$n2S7NQ2J!sd'2N!s0+K!s0'1z!#t&$6AO1O1O4g02o7S7OO4S7PO3S7Qg030;S7Rg031CS7Sg032KS7Tg033SS7U!&lE7!s%XeO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7!sv$fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7ng034[S7oQ5e!#P$$pQ3XO2S7qQ3@!tn$^O1Q7oQ1dO1O4S7rQ7LQ7Hg035cS7sQ2vg036k!sI'!sQ/t!sQ%Q7RQ!vO%!tB%uO1S7vQ52Q4eQ7TQ7S!s+$nQ7oQ54!tT%w!tT&xQ7o!+O?$7yO2S7zO4S7{!s~-x!tu:|!sJ'!tS/vQ58!tC$wO4S7}!s@-nQ54!s@$!xG=!u-%~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O4S88!t01e!t0,!sK%9O1S8:O4S8;!sP'!vo&7]S8<Q8:Q!so%=!u;1E!vX63t!vX$8>!vX%8?Q!vP$8@O4S8A!sf,8?!vP98B!vP7!t//V!t/%C!t/&D!sn:E!uk03tQ4a!uk'!uf$FO1S8GO4S8H!wj94[Q4eQ8CO4S8I!ss1V!ss-!sn$JO1S8KO4S8L!v`,68Q!v[%7TQ8KQ8GO2S8MO4S8N!sK:M!u7$O!uW%OO4S8PQ5vQ7HO1O3S8QO3S8RO3S8SO3S8TO3S8UO3S8VO3S8WO3S8XO3S8YO3S8ZO3S8[O3S8\O3S8]O3S8^O3S8_O3S8`O3S8aO3S8bg038OS8!$%s%6!'Gd$2}Q5fp+024g039dS8d!$|x'8!,Q%$dQ3u!#lP$1d!s?&f!s4&5GO2!#9B'000S8gg03:US8hQ1\!w~&iQ6G!sd'XO!#v^&!so%j!sd1k!sN&1\O2S8lQ5Dg03;=S8m!su%f1O3pB0000i292HapB0129S8nQ!sS$Q8f!#:x,9S8og03;aS8!$+H$3MO2S8q!#iN%1d!s7&r!s4'NO2S8s!t`1tQ!uA%1aO2S8u!uA,1a!uA+1b!u|3v!t^'!u-$1a!u-,!u$'w!sH&!ss&!sh/!sF$x!tF&3!y8$y!va-!$'l+32!tF3z!tF031!tF5{!tF0!sh0!sF$|Q8d!vK%!wf$}Q1eQ!x],A!t?3~!tu&2EO2S90!tu,2E!tu+2F!s\291!tu02E!tu492!tu0!sh0!sF$3Q8d!&t:'9!,>|&43O2!t|-;!tF35!s\$!+[/%96!s\':!s\/4!s\47Q8dQ!&vo&98!t+'5O2S99!t=-6!s_3:!v;'SO2S9;!v;-!+jZ+2T!s\3<!v;1S!v;5=!v;1T!v;3>Q8p!#k2,\O2S9?Q1pQ8l!xf'PO2S9@!tG1AQ8dQ3W!u^&B!sQ'WO2S9C!u^,3Z!u$3D!t>$l!t>0EQ1m!t>-QO2S9F!s]1G!s]$!#gn'MO2S9HQ1tQ!}H,OO2S9I!s]1Jp-0Q1y!#}&2g03<RS9KQ1yf1O2S9L!#}4&g03=0S9M!#}96g03=TS9N!#}U7!$',Ag03>8S9Og03>_S9PQ1yQ13O2S9Q!#~%%S9Rg03?BS9S!sp7f3O6S9TO7S9UQ4TQ5~O1Q9RO8!#~a:i2:4__x1!xw$:i2;4__p!s4%;S9V!v7&!#|D%df0O2S9W!v+%X!s:&!s3$Y!yF-:!s+$;S9Zf0Q!$#<%bO2S9[p,1Sp+06NO3!$#}$i2<9__sat594!tf%<i2=!s9+!ts%=i2>!s9+7!s9$>i2?!s9+8!s9$?i2@!s9+9!s9$@i2A!s9'5!$%?$Ai2B!s9+1!s9$Bi2C!s9+2!s9$Ci2D!s9+!ty%Di2E!s9+4!s9$Ei2F!s9+!u4%Fi2G!s9+!u4%Gi2H!s9+!u4%Hi2I!s9+!u4%Ii2J!s9+!u4%Ji2K!s9'6!u4%Ki2L!s9+!u4%Li2M!s9+!u4%Mi2N!s9+!u4%Ni2O!s9+!u4%OS9\!$2ul2}O2S9]!$,gB!#4P%}O2!$,o&S9^Q8eQ8g!#;\&NQ3`O1S9_O2!#55+9!$5\,[Q1\!s7$S9`!#3>0!#5=/9_!#5=2!#5:/!sb0!sC$iQ8kQ8nQ8oQ8qQ8tQ8uQ8vQ8wQ8xQ8yQ8zQ8{Q8|Q8}Q8~Q90Q91Q92Q93Q94Q95Q96Q97Q98Q9:Q9;Q9<Q9=Q9>Q9?Q9AQ9BQ9DQ9EQ9GQ9HQ9Jp-0!#3~8Q!#3o+Q!#3j8Q!#3e99TQ!#4#Ug03?fS9aQ1yQ9QQ9]O3S9bQ9Og03@IS9c!x[$IQ10Q30O1O3S9d!xW'!#4594O6S9eO7O7!#44'!ya@!t=$Q!t80`O1O3!t5&!#4n<!#4f$!#4^$i2P4__p!#Vy$P!v},1Zf1!#4q&Kf0!zj&fQ32O2f!$hR%!sA$1!sA$!y13!#4}%!s+$Pf0Q3JQ1!$W]$+05XO!|\%!}|%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Oi2Q!~7+!v8%Qi2R!s9+!vE%RS9g!|t'!{M~!{M8!{GC!#;oU9Q!yD$!zo'!#40$5eO2S9hO3S9i!#;s'j!soBiQ64Q9b!y}'7!y}A!#;Q'f0!y`%!tB%kO2S9lQ1GQ9kQ9f!#^<$112:f0p,1SO!#7O$!y8~!y8AO:Q2YQ5x!+'-$9mQ9mQ1!+2k$?Q9mO1S9ng03@lS9o!#O-%C!,-;&3AlS9pQ!#_}$DQ7KQ1yQ!#_s~!#_sSB!#_s1B!#_s1B!#_s1BO!#_sEQ7MO3Q!#_i'B!#_i'B!#_i'B!#_i-!'IC$4Q7OO4S9qQ7qO2!$:A$1!#V]&O4g03C0S9rQ9m!#A~$s!+4q%yg03CRS9tf0O1Q9pQ9q!#W3'2O3S9uO2i2S2bs!zE$SO2eQ!#dg+Q7PQ7rO4eQ7GQ7HQ7QQ7tQ8aQ5t!t+%Q9p!sJ$!sx'S9vQ9vO3!sk4tO4eS9w!sn-{Q8`g03DOS9x!sQ+!%q_&Q57p+02ag03E]S9!$st$7Q1y!tE&57f0O3i2T1z!u-$T!$K[%57O2Q3L!sR$!,4U$hQ3MQ5q!#a~$9zO2S9{O2S9|O2g03F;S9}Q57Q9|g03F^S9~!#MR':0!'Tv&yQ3YQ1dO3S:1O1S:!,8G&55Q1K!t1$YQ56!tH&!sd'3!#i0+S:4g03G?S:5!sF,6Q8j!#F{'Q:3!#?k$:!#P3$!#8s&S:7g03GfS:8!s`,9Q1G!t`&2S:!,E/$!s7$!sk%JQ:3!sB$!sk,;g03HMS:<!sk,=Q:1!u='6!uS$!sS'>g03I3S:?!sS,@!sS,:3Q55!sS,A!sd$!s=$1yQ9~!#Z+':BQ!vF+3u!vF-G!vF%!sN+C!vF/DQ:5!sA,E!vA1C!vA&C!vA2FQ:8!s[,GQ!v10C!v1&C!v12HQ:<!s[,I!v+-G!v+0JQ:?!sN,K!v#-CQ3u!sN,L!s_$!s=$!v#$!#W<+:M!v$+!s;$!v%,A!v%$!sP-N!v&/OQ:5!sB-P!v'1N!v'&N!v'2QQ:8!s\-R!v+1N!v+&N!v+2SQ:<!s\-T!v,-A!v,0UQ:?!sO-V!v--Np,1S!sP,W!sa$y!t:$!y0%!#TZ%:X!y0-W!v,,3Z!y0&!sN'Y!v+/Z!y0$!sA'[!v'1Y!v'&Y!v'2\!y0$!s[']!v&1Y!v&&Y!v&2^!y0$!s['_!uX,3Z!v%0`!y0$!sN'a!v$-YQ3W!sN,b!s_$!s=$!v#%!#[O&:c!v#,43!y--;!v#%!sN+d!v#/eQ:5!sA,f!v#1!$XR%:d!v#2gQ:8!s[,h!v#1d!v#&d!v#2iQ:<!s[,j!y&-;!v#0kQ:?!sN,l!v#-dQ43!sN,m!s_$!s=$!v#&!#]r%:n!v#-:!v#,4!v#'!sN'o!v#/p!v#$!sA'q!v#1o!v#&o!v#2r!v#$!s['s!v#1o!v#&o!v#2t!v#$!s['u!uW,4!v#1v!v#$!sN'w!v#-oQ4:!sN,x!s_$!s=$!v#%!#\|0:y!#9o+1\!#9o%zO1S:{!s<'!sV+K!-7Q%!$H/-!sk%|O2Q3Q!vO/}Q:5!sL3~Q6GQ1ZQ9F!u{$Q!,wL%!sY&;0Q:8!sY2;1Q!$_L$1dO2S;!$S-$!s7$3Q!v^%!,L/$!sl-3Q:<!sl34Q:z!v<'|!vd/;5Q:?!sT36!sT,3!'th+!sZ,7!sk$!sC%!vp%!#b-/;8Q!vZ,o!vZ7!sU19O2Q3P!vZ-;:!vZ$!sL1;!vZ'@!vZ$P!vZ2<!vZ$!sY1=Q!vO0P!vO&P!vO2>!vO$!sa1?!uy,;9!vO0@!vO$!sT1A!vO-P!$Z%+!sZ+B!sk$!sC%!vO%!#c`/;C!#A2,M!zA%;DO1S;E!ve's!ve03M!$M=0!sk$FO2Q3O!ve/G!ve$!sL1HQ!#m6%!s4$I!vp$I!vp$O!s:$!v5,J!vp$!sd1K!sP$M!zL&L!~+'M!tG$!v{$O!v{2M!v{$!sl1NQ;D!v{'F!v{0O!v{$!sT1P!sT,3!'~}+!sZ,Q!sk$!sC%!#>J+!sa$RQ!v`'!#>J-M!'`%'!sK$SO2Q3!#>J-;T!#>J'!sG$UQ!vF%8s!uc$N!vF2V!#>B'!sT$WQ!v60!#>B%3!#>B1;X!#>B'!s\$Y!v1-S!v10Z!#>B'!sO$[!v+-!#>B0;\!sa$y!t:$yf5Q5sg03IYS;]g03J?S;^!xg'O2Q;IeS;_O1S;`!xr$WQ1Gf0!sD&S;af=Q!sE%b!#86'f8O2S;cQ1Gf8!sO+dfEQ5sQ;]Q!t,%!}L%Q6GeS;eO1S;f!sf,@O2Q1Gf@!sK&S;gfMQ!sL%h!sL,H!sL%H!sL+ifU!t10!#9Z$Q8jeS;jO1S;k!sc,!~B$GfP!sK&S;lf]Q!sL%!,e8'df!#y`$fX!sL+nfe!sL&o!sL,`!sL%`!sL+pfm!sL&q!sL,h!sL%h!sL+rfu!sL&s!sL,p!sL%p!sL+tf}!sL&u!sL,x!sL%x!sL+vQ5l!sE+Q1Kfz!%z^$;wO2S;xQ1GQ;wQ9|O2S;yO2S;zQ1ZQ!s?+!#NT-!yU%{O2S;!sU$}O2S;~g03J`S<0Q;xQ;y!s+$}g03KIS<1!s4$xQ5sp-0Q;xO2O3Q5oQ1!%#V$GQ1yf!#ef$!#fO$y!#R^$KoQ1Gf1f0O2O1i2U1y!sJ$U!sP%S<2Q;wQ;w!#PQ%;wO2Q9|Q;|g03LMS<3!t-'!s%/[!t:0!s19[!sS&!s~$g03M3S<4!td+MVS<5Q1[!tg&4O2i2V1m!sc$Vi2W1n!s1$WS<6!vQ$\Q6HQ9{Q;{Q!ta9h!taFh!ta/Q!t\'Q<5Q1h!tW,!tR%!tM'7!wr%!sZ&!w{$<8Q9zQ3Mg03N:S<9!$sh%!t&&qQ5q!tO:5p!#TW&qf0O1!t9&2S<:Q4eQ3MQ<8O<OBOBS<;O<O6S<<!#b40!#b-9!#b$/!#an,!#lf$!yz$<=!#la+;{O!#la&;|!#5X&!#4c%<>!#lY/;{!#zp3<?!#l\/!sh0!sF$@!#gC&!s%-7LQ5wg03N_S<Ag03OKS<B!xx%P4S<CQ1yQ4cO2S<DQ!s?+]S<E!s1%QFS<FQ1yQ2j!$bC&<GQ!s]&aO2S<HO3S<I!sb%!s?'!%/N&S<Jg03QgS<!$@E$3RPS<L!x=,M!sW'^O2S<NO3S<OO3S<P!$><$3S9S<QO2!u;+SeS<R!t9'E!s+$!t[+dO2S<SO3!tX1bO2S<T!s:'H!s\4`O2S<UO3S<V!#^e%<A!sT'O!sq1eO2S<W!sq-!s/%UQ!uS$Q<MQ<JO3S<X!#_X'<QO2O2!#gP&O3S<YO3!#|x,TQS<ZQ1y!#tQ&f1Q!s6%!s+%!#}<$2O2S<[f5!sA0!sW'5!sK&5O2S<\O4f5!sA'O4!s4$!s[/!s|/3O2S<]!sU/S<^!s5/!sb2!s\%4O2S<_!s\1`!s51aO4O4O4S<b!#rNC!$#Q:ToS<c!$#QU2Q!yo+dg03USS<eQ6!#p~'6S<f!#qpIPQ1yQ2]O2S<gQ<e!#k]$g03V:S<h!v3$d!sK&11!+$#$2O3!s8&4hO2S<i!#rF,S<j!$$F+!#uRO!#zIB9O!tU,3o!}$%k!#m?&<l!sfA<kQ64!#tN/1!,pg&O3S<m!#mW'S<n!u6D!s=9!x5W<mQ!w}3o!w}Ja!sf$g!#pK&!zl$pO3S<q!x3+Q!x-&mQ9QO3Q<kO3S<r!wq-s!uaC!u3Ai!u30S<t!xh}<g!t4+u!#syX!vN'9]O3S<v!ye$!#{L&S<w!#{O:!wZ$x!#{O/!z~^!#uH03@O2S<yO3S<z!tX+{!w;Bz!{/1<O3S<|!z}+O8O8S<}O8O8!#|bBi2X4__x!#>\$Xi2Y4__x3!s4$Yi2Z4__x4!s4$Zi2[4__x5!s4$[!s+$;!#<l5;Dg03V]S<~!#=@$!#Kv$f2!#N?'f5O2f!#ky-=0!#G'+4O2S=1Q1Gf4!#G-&=2Q:1Q!su'S=!#p|%Q1Kf4!{X$!#]\'f3O2f6O2S=4!t''!tL&5Q!,}~$!t5'5O2S=5!s6'Kf5!#~q$32O2f9O!%2`,d!sD%!wj$=6!#@Y$=6!-Sn%!#@[/=7!s5/!#@4,!$#_$X!s+$Y!s+$Z!s+$[!$#w$f0Q3JfHp+01GfGp!$#w$1HfMf=p+0!#uD$Up+06^O;S=!#yu$!#y{kO4i2\2H!$1;$\i2]2H!y:%]i2^3H1!#{:$^i2_3H1!$4d$_i2`3H2!$3j$`i2a3H2!s@%ai2b3H3!s@%bi2c3H3!s@%ci2d3H4!s@%di2e3H!$7h%ei2f2r!uF%fi2g2q!s2%gi2h3H!$7T%hi2i3H!$7t%ii2j3H!$8<%j!sk'k3H!$8u%ki2l2r!t+%li2m2q!s2%mi2n3H!$9U%ni2o3H4!$'{$oi2p3H4!$5y$p!tr'q3H4!uu%qi2r2r!t+%ri2s2q!s2%si2t3H4!tr%ti2u3H3!tr%ui2v3H3!tr%v!s+$ci2w3H3!s`%wi2x2r!tY%xi2y2q!s2%yi2z3H3!s3%zi2{3H3!tr%{i2|3H3!tr%|!s+$bi2}3H3!tr%}i2~2r!sR%~i302q!s2$30i313H3!tr$31i323H2!tr$32i333H!ya%!s~&ai343H!~~%34i352r!s?$35i362q!s2%6i373H!#3Q$37i383H2!t:%8i393H2!sM%!v#%`i3:3H2!tr$3:i3;2r!xs$3;i3<2q!s2%<i3=3H2!tr%=i3>3H1!tr%>i3?3H1!tr%!{C%_i3@3H1!tr%@i3A2r!t+%Ai3B2q!s2%Bi3C3H1!tr%Ci3D3H1!tr%Di3E3H1!tG%!{q%^i3F3H1!tM%Fi3G2r!s2%Gi3H2q!s2%Hi3I2H!td%Ii3J2H!tc%Ji3K2H!t\%!$'A$]i3L2H!t<%!$'M$0i3M1q!s7$Mi3N2H!v@%Ni3O2H!tX%Oi3P2H!u3%P!s[$\i3Q1H!s7$QO3O6O8Q2YQ!$'}-9nQ!$'p053O1Q4eO4Q!$#z+Q!$#u%57O3!#Oi%SO2e!srD1K!$$P&vO2S=9Q52!$%=$!t,9!sR&zO2!t51!$$%1{!$$n0|Q8_Q!$V455p+024Q9\Q9^Q!$4a~!$4a~!$4aF<pO3S=:!#>4&=;!sdA=:!$4Va4O2S=<O2S==Q1GQ=<!$4V~!$4V_!z[Jx!$0o5!z]%9u!zF>|!$063^Q!$/X/}Q8]Q!$/S-!&t$%!zZ&]Q!$/N%5Q!$/N+5f0O!#Ao$T!zp~!zp_!ysC<eQ!zK+!yqE!um%=<Q=<O3!yX~!yXT!$2:%9|O2Q9}!s1%!#dy%99Q1G!sC'S=>!#Co$!s<+;!s<$?O2Q<0Q99Q=>!s+$?Q<1Q99Q99!#d>%99!#d>A<2!yC%!#_i&5!#co&Q!#_S$!y7~!y7/<=Q<>Q<?Q<@!#55T!$K9PR!#5OA!$IP31`O1O3S=@!#5T'AO7S=B!#Mwe!#6P,C!#6PF!#MP/!#6RG9WQ1JQ9f!$Wx$=DO2S=E!#JR/1!#6l%FO2S=GQ1GQ=F!#JU2!|@+p+06PO2S=!{L%!|H~!|HA!s+$Q!s+$RO4!#?]I1KQ=9Q58!#>^Ew!#>^A}!#7>/88Q8\!#7+/!%xi+!${B$!s0'p+01L!#7:%!sE-!#4R&!$DQ'!#7H~!#7H~!#7H$9QQ<eQ!$a:'!zgAS=I!uw+f0!uo%1!s>$Jf0!v0&VO1!#7R~!#7RJ!wx,!#7Y&!s8/!#u[0!s?'O2S=KQ1G!sc2S=L!#7y$!sC3!#8$$M!#8$$=KQ=L!s+$MQ<1!s/$K!#8$%=K!#8$D!z?6!%k/&!tm,!#8=~!#8=W!$XW$!s%8Q!#Za1!s%%7LQ5wQ!#n;+!#la$!$MZ$\O2S=NQ<SO3S=O!#n]3DO3S=PQ<N!#mu1N!sP4WO3S=Q!sX$!#mT'S=R!tK'!s`+!#nC'D!#n`0_O2S=S!t8$S=T!sk+!#n?+!#n<+!#m/5<_f7!#l\/7O2S=Uf6!#mi/2!sT'\f7!s?01Q<]O4S=V!#;{Z!#bK89O6S=W!s[R:O6S=X!s[R;O6S=Y!s[R<O6S=Z!s[R=O6S=[!#f2]!#lc'!#w9%=\!#iN%6I!#n{&kO2S=]O3S=^O3!#fX/!td;>O6S=_O7!s$,!#j%_!tV&lO2Q<eg03W:S=`Q1yQ=]Q65!#p,'S=a!t5aQQ<eQ=^!su+b!#k8w!$l?$4O2S=cQ9OQ=!$lE&S=d!vo;?O6S=e!veE!#r[cRO2!t\+f!t\;@O6S=gO7S=h!t_~!t_%8!t_-i!t_;AO6S=jO7S=k!xp`6I!wW$\!t@+l!suf!u?&2!|p+!#ue&S=n!#HcB!#IuCQ!#H6/S=oO7S=p!#n_$!s$,!$lMEX!s+$Y!s+$Z!s+$[i3R4__x6pB013Ri3S4__x!sZ$3S!sH$;!s+$Pi3T4__p3!s@$Ti3U4__p4!s4$Ui3V4__p5!s4$Vi3W4__p!sx%Wi3X4__p!sx%Xi3Y4__p8!s4$Yi3Z4__p9!s4$Z!#<RS1Zf7Q1Zf8Q1Zf9Q1Zf:Q1Zf;!#nX+!$2h$\f4O2!#n_&<O2!s$,!#Ch%7Q2Mf5!%i4-!#q-+!sf$6!s:$!s}%24f7O2!$<@$!#ox&9O2S=qfB!s:%;cfDO!$ov$\f8O2S=rQ=r!s@%!$=Y$!#oh4!s+J!#owA3R!s+$S!#p'$!s+$P!s8$T!s+$U!s+$V!s+$W!s+$!sn$3!sn$3Zf0Q9[Q!%}a$!#NY$sQ2:Q3HQ1mQ35Q34Q33Q1eQ2Lp+06XO1!$GD,!$h7&!$Cu$!$LD'!$H|'I!sY&p+05Xp+06Ap+06Cp+06Jp+06!sy$P!/#1+D2O!#O6~!#O6}!#Nm%nO2S=tQ54!#OAD87!#OA@88!#OA0;Q8[!#OA/!&L-+!#H$$!s0'p+01M!#OA&!sE,!#OA'!$l\&!#OA~!#OAI=IQ!#Ms$!tb$!#Ms~!#MsN!vR+!#Ms'!s8-!#Ms0!s?'O2S=uQ1G!sc2S=v!#Ms%!sC2!#Ms$w!#Ms%uQ=v!s+$wQ<1!s/$u!#Ms&u!#MsE!xq5!#Ms&!tm,!#_2~!#_2~!#_21=p!#<F'=p!#\hMGf0Q2TO2S=x!#cG%YQ1Gf1!s;&y!#\Q2!vY&!#4i$67O!#|v$!#\T~!#\TxtQ5e!#49E:!#49A;!#490=Q8Zp+06<Q1G!$u{%8:O2S=z!s4'7O2!sm6=!sm1AQ8Y!#5$/!'Gn%Q5Hp+02A!#mI&H!#4k+5H!#4d,!#gP%H!$tJ%H!#i6+HQ9|Q:BQ:DQ:EQ:FQ:GQ:HQ:IQ:JQ:KQ!$o71:MQ:OQ:PQ:QQ:RQ:SQ:TQ:UQ:VQ!$lX1:XQ:ZQ:[Q:\Q:]Q:^Q:_Q:`Q:aQ!$j%1:cQ:eQ:fQ:gQ:hQ:iQ:jQ:kQ:lQ!$gR1:0Q:4Q:6Q:7Q:9Q:;Q:=Q:>Q:@Q!$t01:nQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ!$eM1:yQ:}Q:~Q;0Q;1Q;3Q;4Q;5Q;6Q!$b,1;8Q;:Q;;Q;<Q;=Q;>Q;?Q;@Q;AQ!$_-1;CQ;GQ;HQ;JQ;KQ;MQ;NQ;OQ;PQ!$[[1;RQ;TQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q!$Y+0Q;`Q;aQ;bQ;dQ;fQ;gQ;hQ;iQ;kQ;lQ;mQ;nQ;oQ;pQ;qQ;rQ;sQ;tQ;uQ!$TY$;zQ;~Q!$M]a!#4U,!$LI:!#Zr,S!#YM3IQ<U!$IM;=Q!sM-!s8%SQ!$I44!$I&-Q!$FTD!$CrD!$B+\!$A>X3tO2S={O3S=|Q<eQ!$@}-=}!sy+!$;hHp!#K}9!s+$!$;H6=0Q=2Q!$:F03tO2Q!$:5+S=~Q!$9#ZQ!$8St!s-$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!&VQ$g!s+$!&U~$i!s+$j!sJ-k!s+$l!s+$m!s+$n!s+$o!s+$p!sz-q!s+$r!s+$s!s+$!&W8$u!s+$!$6N%!s+$w!s+$x!s+$y!s+$z!s+${!s+$!$5~%!s+$}!s+$~pB21!$5d&!s+$!$16$!$5V%!s2$!$1q$!$3B$!$27$7!s+$!$2O$!$5-%!s2$!yI$3;!s+$!wN$3!wN$3!wN$!$4^&!s2$!wT$3!wT$3!wT$3!wT$3!wT$!$46&!s2$!wZ$3G!s+$!$2]$I!s+$J!s+$!$3i%!s2$!$3c%!s2$M!s+$N!s+$O!s+$!$3L%!s2$!$3GKF!$3G=H!$3GS=9Q5E!#>-E@!#>-AA!#=?0BQ8X!$3<53u!$3<~!$3<~!$3<R={O3S>0!#Z&&>!#5rA>0!$3<`3tO2S>2O2S>3Q1GQ>2!$3<~!$3<~!$3<%8?!$3<W8B!$3<3W!$3</8EQ8V!zX7W!zX~!zX~!zXU!#<l%VO2S>4O3S>5!zc+6!zcB5!zcb!tB$7O2S>8!zc$7!zc~!zc~!zc,D!zcYE!#6'0HQ8U!#LD-!&yJ,!#TS$!s0'p+01K!#ZF&!sE,!#ZF'!%Gl&!#ZF~!#ZFR!tb$!#ZF~!#ZFN!vR,!%FL1aO1S>9O2S>:O2S>;!#Zd%!sV+>;!#Zd0!s?'O2S><Q1G!sQ0O2S>=!#V3$!sC3!tF/1N!0#D$>>O2S>?O2S>@O2S>A!#[&$><Q>=!s+$AQ<1!s/$<!#[&%><!#[&E!yU5!#[&&!u3,Q>;Q>@Q!$wz^!$w5->:Q>?!$w5_!$v\'<8Q>9Q>>Q!$vLM<:Q4aQ>>!u^&>>O2!$v<%>B!#][{!$vQ$!x,%C!$vQ+>?!$vQ'>@!#l20S>D!$vQ/>?!$vQ3>E!$vQ/!sh0!sF$F!%c<L!#o~<!s%'!$+62C!s;$WO2S>G!s:1VO2S>H!$,J'!$uZ'!sc4XO2S>I!$,/2!$-D+!$tU-!ss$S>J!s,%K!$,4P=Uf4!$,-%!}u$L!$+z,!s=%8O2S>M!$,E0S>Nf!st7!$tn&:!sb&!~k$O!$tn0f3!sp1P!#T%B!#z~LQO2S>!%sE'>R!#|?~!t?$SO2S>S!t?+T!#>>AS!sa$!to'O7S>U!$'Re14O2S>V!$&N0>W!usZ=Z!tBA=]Q9O!$&W&!yI$X!tB+YO7S>Z!tG[fQ=[O7S>[!sg[iQ=_O7S>\!vsaa!s+-QQ>QO3!&~N&OO2S>]O!xp/7O2S>!w<,_!tI`>^Q64Q>V!su+`!suC!$&3D!$%Nj!$LE/:!%no-7!#\O$S>a!$%_fpB013R!s+$Si3[4__x!$$U$[i3\4__x!$$U$\i3]5__x10!s5$]!sc$!$%z%!s8$T!#7dJ!$p1+d!#4^$bQ1Jf:f1!$$H,6!$$/%9O2O3S>cQ1Zf=!sM$!{j$O2S>d!sl,<O2S>ef?O2S>!%=s,;O2S>gfAO2S>h!$%p$Q1Kf6f;O2!yr$f9!%:|$:!sQ%i!$$i%!tc$jQ>jQ1ZQ>b!sH$!0H-%!#_C4S>k!$$lC!$$xY3!s8%\!s+$]!#`6$!s+$!$%2%!$$f$=sQ25Q2Pp!$$IAM!sG+!$$A&!#r`+!$$g6!$%B&p+06;p+06<p!$$g6+06Rp+06S!$$q/!#Fl$!#sS~!#sSz3t!#M4$a!#\K>G!#\KAH!#U'3T!#U'0IQ8S!#MX-!-#{&!#U,$3Q!#MJ%3WQ!#MC'3W!$Pw~!$Pw~!$Pw$>5Q<eQ!#Tk'!$aAJ>7Q>7!$aA~!$aAX3W!#w1'!s1$!$aA&CQ1G!sC'S>l!#|x%!s<';!s<$m!$aA%CQ>l!s+$mQ<1Q9CQ9C!$aA&C!#MFD!yC$!%Bs&W!$%5~!$%5~!$%54!$`:f!y|,!#[fE!$`7Q!$_y3!#[l$n!#MU$>n!$_v5Q!$_i~!$_i~=9Q4[!#k3EC!#5fAI!#\-0LQ8R!#\-/!'SP+!#UW$!s0'p+01J!#\-&!sE,!#\-'!%|d&!#\-~!#\-R!tb$!#\-~!#\-N!vR+!#[h'!s8-!#[h0!s?'O2S>oQ1G!sc2S>p!#[h%!sC3@O2S>q!#[J%oQ>p!s+$qQ<1!s/$o!#[J&o!#[JE!xq5!#[J&!tm,!#[J%!#Xq}>CQ>DQ>EQ!#W]~Q!#WR'>HQ>KO3S>r!#VI3S>s!#6:'!#TgD9!#T/Z!#SOH>!#SO-!%B/C!#RoD!#QpD!#QQD!#Q2m>Q!%Eb$!#Q#&!#Pt,u!t3+!#N2t!s+$!s8%\p!#Mqa9W!#Ky&Jf:f6O2O2Q>cQ>dQ>fQ!#Lr-;f6!#Lr-!#L2~!#L2n!#KZ&!#L2J!#Lb&p!#L2~!#L2~!#L2YV!#L2EK!#=JAL!#=J0NQ8Q!#K=~!#K=B!s%%!#D~2!#d:%[!$jT&>v!#cc_!~m/=m!~m1!$^W+>w!~m+!stGQQ=mO3S>x!sl0!#3AN!~B-!}w'1f0!}w'2O2S>!sA&f1!s5%zf3!#EY0!}f/!$P\-!#uF+!#@H+!{{$O4S>!$4_$!#@P~!#@P@1J!$GS&MO2Q=z!zd6N!zd1!&mm'!zi~!ziZ!zYE!ynQ>x!zY5!ykY!yS'Q>z!yh%!yR>Q!y'~!y'SO!y';PO4eg03W]S>|!y0%O2O6!s$Gg03X>S>}!su/!&u%%rQ8bO3O4S>~eQ>~g03YE!s?$!tJ'CQ9qO3!sU&8!s^'!&uj'!&v@'!&vs+!&w>&!&wP'!&x'+!sA+!&y,&!&yZ'!&zK'!&zs'!&{N+}!se3!&}>+{!sA4r!|:'O3!s$GS?0f0O4Q!v;+CQ9qQ?0O4S?1eQ?1g03ZSS?!#fA$!/XI%6EQ2hO2S?3!0DT66EQ3jO2S?4Q3kO3S?5!sG6mO2S?6Q3nO3S?7!sG6qO2S?8Q3vO3S?9!sG6xO2S?:Q3{O3S?;!sG6}O2S?<Q3~O3S?=!sG541O2S?>Q44O3S??!sG67O2S?@Q4=O3S?A!sG6?O2S?B!/fa,S?C!sM6CO2S?DQ4FO3S?E!sG6IO2S?FQ4KO3S?G!uB6SO2S?HQ3\O3S?I!sG6_O2S?JQ3dO3S?K!sG6fO2S?LQ3hO3S?MQ5DO2S?NO2S?OO2S?PO2S?QO2S?RO2S?!t>$TO2S?UO2S?VO2S?WO2S?XO2S?YO2p+04mQ?2Q?5Q?Y!'~o$?2Q?7Q?!+5|$!s4$9Q?Wp+04a!s4$;Q?Vp+04]!s4$=Q?Up+04Y!s4$?Q?Tp+04U!s4$AQ?Sp+04Q!s4$CQ?Rp+04M!s4$EQ?!+Li%?2Q?GQ?Pp+04H!s4$IQ?Op+04D!s4$KQ?Np+04@!s4$MQ5Dp!+bS$b!%pT$!s$9!vZ,?3Q2iQ!&W3'E!&W3~!&W3ZC!&W31C!&W31C!&W31CO!&W3TC!&W3'C!&W3'CO!&W3,C!&W3-?ZQ7TQ7vQ7oQ2!%pD$?[O2O!/og/?4!vy&?Z!#\V$!sD16!sD,7y!sD48!sb->!sD4:!sb-!'0T'z!tV%\!sT4<!sT-oQ1\O1S?]!sL4>!sz64!-z:$?^!sT4@!sT1!'2+,49O1O2!'+p$7yO2S?_!sd4B!sd-n!sD4D!tX7E!tX%`!sT4F!sT7J!sT%a!sT4H!sT08D!tq&b!sO4J!w%7b!s}%c!sT4L!sT7:!sT%d!sT&!,R$4!s$/S?eeQ?eeg03ZnQ?Z!}D&LQ6@!%y0$\6S?fO2S?gQ!+3/$?fQ1\Q?[O4Q7LQ!s=/3iQ8C!s=6lQ7y!s=6pQ8>!s=6wQ?\!s=6|Q?]!s=540Q?^!s=66Q?_!s=6>Q7n!s=6BQ?`!s=6HQ?a!s=5!'}X&?b!tt6^Q?c!s=6eQ?dO4Q5vQ?g!~|?O3S?hO3S?ieQ?iQ?!$~X$eQ1!/Mn%bO2S?j!$~o%!#bg%!+Q=%S?k!sM$2sp!sN&lO2S?!&;8$!'wU$!'pi-!sH$nO2S?o!ss'm!sH$l!sH0!t#$q!sH'p!sH$o!sH0rO2S?s!sH't!sH$s!sH0tO2S?u!sH'!1[E$!'pz+!sI$vO2S?w!uL/!,\C,2S?x!s[$!#7\'1!0in$7O1O1S?!|X$zO2S?{!sh1D!sh-|!sh$D!sh2!/$C$?}O2S?~O2S@0!sh1Ip+06D!sh$@!&ND$!s8'Q!s[$@2O2S@3!s[1H!s[-!w<%!s8'!$rx$@5O2S@6!s[1L!s[-!&|H$L!t818O2S@9!s[1M!s[-:!#h3+!s[,;O2S@<!#?x$@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@!sN$EO2S@FO2S@GO2!zB$eQ?j!#P-~!#P-?9VQ9!%,$$!%Sj&QO!',G%!s+$!#Mi~!#Mi:!v&&!up/!v65!v&up!'#Ht=AO7S@H!#SNIQQ64Q!%[2+@I!&}bHp!&}Q,=!yz$J!${p$!~\$@K!#SB3;f0!&},+!x^~!x^JO4Q?2Q?mQ@G!s/$kQ?l!{v~!{v@!xrs!#~[@!$[P$!~z$L!$Ca/Q9TO7S@M!#mc+R!xzRQ1JQ3Cf0O!1N[$@NQ!'9-6f0Q1c!+1S$+06R!~X~!~X~!~Xh!s%D!~ys!s@;e!s@<!%GU85O6S@O!s[R6O6S@P!s[;<x!suR8O6S@Q!$G~;!%TU;!%T:<!%Sw<!%S\<!%SA<=_!#6xC!%Rh-!s$;!}D+!#7@K!#v2-B013U!s+$V!s+$W!s+$X!s+$Y!s+$Zi3^5__p!$Ej%^i3_!s5$1!s5$_i3`!s5$2!s5$`!zsK!'79%f2Q1Zf3Q1Zf4Q1Zf5Q1Zf6!%H'>f<!$gb$3!#LO=Q!#9U6!#vO-!s+$!%EgA!s+$^!s+$_!s+$`f0Q3DQ3=Q3<Q1tQ37Q1pQ36!%Ew1!#4g&5YO!#4O$!#:a~!#:aFoQ@FQ?2Q34Q?n!#:a~!#:a~!#:aP3Q64!#:V1!#:S^GQ!'Lh$f1O2!#:P;k!#N$'p+06P!#:T~!#:T~!#:Tt!vd$!s%@!$1j2I!$1s5!$ak1<SQ!$aR$!s$%!$201!$aQ=!$`[&4Q>O!$aL,>L!%ga1!sb?8!$a?%;O2!$a<3=UO4O4!{<Z!#8{?!s@;e!|2X!#|f+!%eI2S@RQ=gO!%e,f!$b5/]O2S@!$b5&!$3yC!$5Qe!vO;fQ=j!%co[<u!#?V:BO6S@T!%hWb!$6&0@S!$6&6!v9D!$_Hp@IO8S@UO8S@V!$7?0!$7Axi3a5__x!#?H%!'kW$!#@DB!#3|U!#?7,Zf!1Wk+f0!$^U%8O2S@W!%`I&>!#?C'1JQ1df7O2S@XQ1ZQ>eQ1Jf<f7O!%`c-!sj%;!%`J,1df=O2fC!$Ch%efE!ss&!$8{%<!$8{/iQ!$^\%Gf:!'l|3!s+V!$9E_3ap!#AzE!$9]'3I!%`=,Pp+06YO!$^rAY!$04'!s0$I!s0+H!s0+!$9p4!#<^+5Yp!$9o&=p+06Dp+06!t#$Qp+06Sp+06T!$9o/!#<#$!#Bz~!#BzFqQ@EQ?2Q1mQ?p!%2|~!%2|^!#8GVI!#V80!#B[LS@!$0C$JQ1\f0!#BN3S@Zf0!xz+!x@%O!%Xd~!%XdE!#Uw~!#UwV!#5NA!$M8=!#BC4!s/&!%Ps'UQ!&'2$!#BWB!$M^E!#SPo!#ASS=g!s@;@RQ=j!#Sh7!#<]:!$Ox~O!$v8+!#?Aa>^!$|;/!#At\!#@sF!sd;!%|O;CO6S@[!#AtnV!${+$!$=V3!t0`=\Q64!#Bh5@U!#AP~!#AP&pB!#Z_Q!#3$X!#Yf2!#AU$f>!#AZ4!#A&$32O2f?!#Yx/!#@~$6O2S@\Q1ZQ>gQ1J!$Rp$!$yv3:!#A[&>e!%zZ$ZQ>gfF!#AT-:!$yE+8!$yE$9f:O2S@]!#8x%9O2S@^!s?$!#Ad`!$S}mpB!#\T>!#Ad+!%{%4!#Ajk!#Aa'l!#AaS!#A[~!#A[PsQ@DQ?2Q1pQ?r!#A[~!#A[?@YQ!#?b$o!#?b'HD!#?b~!#?b~!#?b{!#3i;!%=h2!'3m'KQ1yQ=NQ<HO3!%>B/!#ZlF<]f5Q<\O4f2!#Y|,1!#ZN15Q<`!#Z4]!#n8<!#mu~!#mub!#[DH!&B$2yO2S@_!wK$!&A}/!&Ab0!#?rF!teW65Q9OQ@_!tD+!&?7E!&=xD!&<a,!#==+!%lh_B!#pPP!s+$^!s+$_!|GT!#o|G!#=,13O!&9%8O!'$n,!$:1$f4!#X&$Q1ZQ@\!&8g&=5!&8]$JQ1\f5O2S@`Q1Gf5!#<IH!#<1A!#qA`!$iB+>Q3G!#q87!#;|,D!&8#?!#;T'J!#;J,!#Pa$!#7;$!#;@~!#;@FuQ@CQ?2Q1tQ?t!$6L~!$6LG=s!vx+!vN$!$6Q~!$6Q~!$6Q~!$6QY!#7SH!$0i%!#GV$9O!$6T+!#KO-!$6^U!#3C&3:O!2wm&Q!$6`:t!xr~!xrV!|7&wQ@B!|7$wQ?vp+055!$1+~!$1+b!#879!#Aa:!#Z,=T!%X7&@a!#AoQ!#uL$Mf8!#An,!s2/2!#uJ96O2S@b!#uy6_f8!#Bi$3!sa4!#uk$!#um\!$0`~!$0`0!s@;!#\6U=j!s@;@!$6#;@!#CUa!#CL$38O2S@c!&^IIDO!$2|9!#Z%f!#xI$^O2S@!'Ol'9O2S@e!tl%@c!#\}`!#yuE@e!uwBEO!#[\b!t7&d!uB~!uB%!v`%4@!&\a'!uJ;FO!tV]!#{%<G!s|0!#x\0!#^-n!#H1aB013`i3b5__p1!&[;$bi3c!s5$!&[<$c!#7Me!$9V<!#^n,f?Q1Zf@Q1ZfA!#Hv,f5!#Hn&B!#Hn2O!#_#+Kf7f8!'K_$Q1ZQ=qfEO2Q=qQ!&ZF$HO!&ZP&JO2Q!&ZF%Gf8!#^?Z!#^9S!$;[f!s+$b!s+$c!#IR+GQ3F!$;m@Q2DQ2AQ1}!#?v+!&Z[9!$[~&!#Id'Gp+06Hp+06I!#In2!#Zs%!#?C$!#@c~!#@cF{Q@A!s/$xQ?z!$<g~!$<g~!$<gO!&n,$!$<glJQ24!$<gB2:!#e3,+06K!#LE~!#LEN!xX~!xX~!xX,!#LECQQ9OQ!%p7'!xX-!s]C!+ak'?y!#;O'!#LdVf0!%hw%!$\H$?y!%0a5!y9$5!y9~!y9W!#3#$@0Q@!$|;$|Q?~!$Hh~!$Hh~!$HhP5!#3#r!#^F&!#3+B>!#\;,+06J!#3+~!#3+~!#3+~!#3+|!%|H%=!~M,!#34V}!&}@+@f!#37Z=!#37,}!#37:;!yD~!yDW!#37%3Q@?!s/$1Q@2!yX~!yXC!#H$>!#XL$=R!#Wm5!'6,D!'0-D!'/Y[=dQ=W!#Mj[=fQ=XO7S@g!sg[iQ=YO7S@!#oUD!&%4ORO8O8S@i!#O/r!%XjO!$+>&2Mf4!,jf/@j!sB&!3]D%f5!s=%k!#Ce+6!%~a&ZQ;cf;O2S@lQ1ZQ@Xf=O2S@!,ym$\!$H?$nQ@nQ@X!#M,z!%Y,::!'#\%!$'Y>!'#\9Y!#3H$Bp!$'1&K!#Kz9!#3>$!#:-~!#:-~!#:-^!#3TD!+4v2!+6c'!3j5&O2Q!+4}-D!'EW=W!'EI0!#4U~!#4UWWQ>Y!#4UD!#46D!#3oq@f!#3o$o!#3o~!#3oC@jQ@k!#ZS%Jf6!#Iu&@lQ@m!~y$nQ1Gf7!#=p0!#3'~!#3',5!#3'~!#3'~!#3'L!#?m%6Q@>!s/$4Q@5!#zu~!#zuG!%6+'Y!%6+%!s5,p+068!#I`~!#I`~!#I`~!#I`Y=o!#4H,=o!%2$UxO2Q=y!#HC71!%;Q,!3S<%!x6~!x6U!{c&9Q@=!s/$7Q@8!#;|~!#;|DQ!#;v;AQ@a!#yCM_f6!$<4<!s+/!#xa&6Q@bO4!$pA-!&Qw0!yyC!&OID!#HV<@Q!#I<\i!#Iz0!#G]&!#:hb!#:b'!#:Y;ZQ=5Q1Jf5f0!$7'&=5f7!s0+9O2Q@`Q@`Q=5!#:Kh2!,9g+!#:?%!$Jt3!#:2:L!},-=!#:$9!}1%!#F,~!#F,~!#F,z!};2>r!};A!&[w-\!|PR!$\cC!$uw\Y!#EYG!#S0=Z!}X`!$[LE!&VQD!$uZ,@oO8S@!'Vq/!$Z;t2!&+zT=5!#R{%5Q@WO3S@q!#y{%Jf9!&\4$@rO!$X]&!&li&bf?O!$Xg,5f:O!$Xg,@]Q@^Q!$XW&!#G+8S@s!#G;t!$XZ-!#GG<!$WuD!$rWH!#4O-<p!#G[6!$rS8!$C\~!$C\K@<Q5D!s/$:Q@;p+05g!#4|~!#4|c1yQ!&;#O!&9l~!&9lp!&9%,!~}~!~}$!&9#^1ZQ=q!~t$f5!#RM$q!$-#$!~}->!~}+@!~}/:f5!~}0!~X~!s+$!&93G!#S#>!$~ARMp!#@91!~hJ!}x%!~h~!~hD!%uM>Q!%`A,g03]>S@t!%uM%F!%uM~!%uMZD!%uM1D!%uM1D!%uM1DO!%uMTD!%uM'D!%uM'DO!%uM,D!%uM-@uQ7mO2S@vO2Q1GQ@v!$LG&!%d<-@tQ@uQ7uO2S@w!sO&w!sO>~O2S@!+|\$Q@x!sO=80O2S@y!sO&y!sO>1O2S@z!sO&z!sO>2O2S@!+uh%@{!sO>3O2S@|!sO&|!sO>4O2S@}!sO&}!$&j$!sO85O2S@~!sO&~!#w,$!sO86O2SA0!sO%A0!sO>9O2SA!,y'%A!#ZS$!sO9FO2SA!#wV$QA2!sx>JO2SA!,Mu%A3!sO'!%tv>SA4eQA4eg03^B!xL$LQ6@!'+E$O2SA5Q5i!'+S%7mQ1!%qp%!s=0u!s=9~!s=880!s=91!s=92!s=93!s=94Q?yO4SA6!s@45Q?}O4SA7!s@46!s@&8!s@49Q2T!t36F!sW&9!s@4J!s@&:Q5vQA5O1SA;!~7=SA<O2SA=eQA=Q?!&y;$!x='!~M+F!~M+F!~M+F!~M/FO1O1SA>Q4^f0O6SA!'/B%A?Q1NQ22O1SA@O!'=^&2SA!$B^$!t:OA>!'</&!t0%B!t0&B!$#+%!t$'C!t$X_!s{%!4KI%AD!s{2E!s{X`!s{%F!s{&FQ!uz1G!%r6$AHO2SAIO2!%}F$_KSAJ!t',f0O!,'y%!tN/g03`cSAK!sN1SAL!t9&L!t90eQAAeQ?2QACQAI!t5%b5SAM!u0,!t5<cMSAN!sN1SAO!t5&O!vE0eQAC!t5%EQAHQ1yQAM!v0,!t09QAN!sI1SA!,7e$QAP!t'3E!t'%GQ5D!t'$JQA>!s|;K!sB&SAQ!su&Q!v13Ge!#>5,!xN2g03d_SAR!#=~%H!#=~~!#=~ZF!#=~1F!#=~1F!#=~1F!#=~U!{D=!#=r&AS!~R%3SAT!w0&T!w00!|H3ARQAS!~%-3SA!4Gz%AU!x`0!s_:_!sZ%!4Fk%AV!sZG`!sZ%W!sZ&W!to1!#:7+SAXeQAXeg03ed!xj&G!xj~!xj\E!xj2E!xj2E!xj2E!xjVE!xj+E!xj+E!#8C-E!#Cj,Q!#9|14^QA@!s=6!-B<%2=!sB6_!s=9`!sp%!#:c,2SAYeQAYQ?2g03fmSAZ!&H0%GQASQ5ig03h5SA[Q2sg03i;SA\Q!-Iv$!&+f$!3}V%A]O3SA^Q2vO4SA_O4SA`Q1ZQ!su3Q!sp$QA\!-CS%2j!2/P$AaO3SAb!sf&cO4SAd!sfBxQ3@Q!tF%e!s^&fO4SAg!s^B!-IE$oO3SAh!s^&iO4SAj!s^A!-GB$!t>%k!s^&lO4SAm!s^BD!s^,n!s^&oO4SAp!#:R%qO2SArO2SAsO2SAt!&,?%!}'$!-wg$5f!,Z4$Au!/'e'JQ1KQAuQA]O2!&/q$Av!#Yd6!#Y^-!#Yp$d!su'!t1&5f!-<A-AuO!#_A/!#wg}1!&_8:!#qC&!#q_1[!#q|/!s2-O4SAw!#xKC!s=9!$bzFa!tM$gQ9hO3SAx!%Aef!,13%m!sr4RO8SAyO8!#h5Y<uQ9!%,2-<{O8SAz!#[@M!'qu-!zA&f1!+$4$!y=,f2O2SA{!#eN%A|!yB&1ZQA{f3O2SA}!sd,!'ZS%!ym&SA~!#Z+9;!&4G'QAuf?p+06TO!t{%!#Wv~!#Wv?!s+$QQ9~!|C+!,v>+fQ!,fj'Au!+$r%!}_&B0O!,1C'Q:5!sc+!,fd-B!#P_%B0!,1M%!sU'8!t:,!,f^,!sU%JQB0!,XH/Q:<!sU,!,f0&Au!,XA,Q:?!sH5B0Q5f!sH+Au!s:&!+$$~!+$$~!+$$3!#5Z;!#4|,!#4v/!#4d+!#cD5!$zW2U!$<d0GQ=SO3SB1Q!,K:$Q<QO2SB!'T\&B!'Sd/SB3!#5EJ3!$#l/!sS13!sS1]!sS2!s2+SB!#Hd%SB5!%=}ZlQ@OO7SB6!#4CC!s=9!+$AJAx!+$$1!t>Bg03jASB7!uCO@P!tRA!,@O$<y!$SV&B8O7!v7<xQ<w!$TaM!%-m0A]!%-m&!+Ok+B9O8SB:!#kqU!#kGBA}!+&]/3Q5eO!,=},2O2f4O2SB;!~s+6OQ!%<L$J!sW%2}O2SB<!/DO+f7Q1JQB<!&,I'!sQ+!#?{'!#8A%B=!#kME!#j{26[!&Nl$f\!#6R%>f\p,1Sf]f;fbp!3>\$SB!#8Q$!#8od!+'r?!+%2~!+%2~!+%28QAv!/n9%!#E;'9pQASQ7qO2SB@!#E;0B@!x>,O2eg03jeSBAQASQA^O2eQ2sp-0g03kjSBB!#Fv&_O3g03lGSBC!#G?,g03mKSBD!sL-SBEO4Q!sv%BEO2n010!s#$20101eQA`!#WQ$dQAt!#G>+4\!tn'!#PK$Aa!tp&!%;B~!%;Bw!&C},!#EbK!#3J'4[O2O3SBF!$mCV@N!#Ch-!sq$2!}X4!&Dc1T!%@j~!%@j~!%@j~!%@jwQ!%@W:!#9ZOa!#9Z3!$gEY!#p}&J!yD%!|~+!yG9JQ3C!&_2%!yQ~!yQR!#5I8vO2SBG!{e&!#5I&G!uW,O2e!#4L%Ab!#5D'Q!#5?+cO3Q!#5:/Q!#55+cO3SBH!#55+H!#555d!#55$gQAs!#55+57!tZ+56!#U:,BI!#U:H!#Tb~!#Tb2!#T%~<q!#S#2!#Rz/!#R7Z=GQ!#Qj'!#QEF56f7p+06S!#QE~!#QEF!+PZN!#O-~!#O-~!#O-}!#N9,!#L|D!#L]D!,fe,!#I&~!#I&,4O2Q!#Hq,!#G~TQ!#GV~!#GV~!#GV~!#GVCBI!#GV9xO2SBJ!#GV1J!#GV/!#93&e!#936f!#93=fO3SBK!#93+K!#935g!#93$jQArQ?2Q99Q1JQ4p!#G0~!#G0|!-vW,=C!#@5O9XQ=G!#?p7!&oO+S!#F8~!#F8~!#F8~!#F8?!&o0K!#KZ1o!#EJ`@J!#E<'4o!#E<?e!xJ~!xJQ!~|9nO2SBL!+x{$!~|+L!uL,!~|-h!~|7i!~|>iO3SBM!~|,M!~|6j!~|%mQAq!#E1,H!#E1+G!#E1-N!#E1~!#E1~!#E1X=|!#E1w!#SX,3t!xf$!#E@PGfD!#E@~!#E@M!+plL!#E@~!#E@~!#E@}!s%%!%''2!-8Q-!s/%VQ<!&_T%!+mr6P!#n/2B1!+mr4SBO!#n#&O!#n#0P!#n#J!-6p<<^!s7,\!-7~4!-6f&BQ!}_Z!-5cJ!-5X,Q!-5S13sO2O3Q!-5C0B!&DiZ<lQ<xO7SBS!sgC!+o\,!#J`:!#nXPQQ!#n'>=W!#n'2!vq;!$\U+B9O8O8SBT!$Z\b!$Z>I!-,M$=1f6O2SBUQ=~!#m\%9!#=i%4!#m\%V!#m\,:Q1JQBV!#m\+!&@S'dO3!s^&5!#mi2!#mo&W!#Lo1!$ZDG!#n%9B>fAf\f@!#m{%F!#m}'p+060O=SBX!vN$!#MR~!#MR~!#MR~!#MR=N!#MR88?O2SBY!#MR1Y!#MR7k!#AT6l!#AT=lO3SBZ!#AT+Z!#AT5m!#AT$p!$hC%!tm%3[!tZ+3Z!#AT-[!#AT~!#ATH!$5F;<[f1QB!%y=F!#Ad[!$4r'>4O3SB\!#Ar?!#6pQuQ@O!#5,D!%;y,<{!#4~W;!#4`0!$3e,V!#C/0!zk'f3!#{\$!s4$\f!/#F%!s\%3!$4C/!#Y}F!#Ck+!$E\'3Zf3p!'wa%HD2O!-5m$!#Cz~!#CzA!,4lL!#Cz~!#Cz~!#Cz~!s%$!#BT,!#ALD!#@5D!#?nD!#>E:!$0CIB\!$0C:!#>u~!#>u2BU!,1T2V!,1T/Q!#>$fQ!#=W~!#=W~!#=W~!#=WD[!#=W9DO2SB]!#=W1]!#=W7n!#=W6o!#=W=oO3SB^!#=W+^!#=W5pe!$s21g03mh!sv/!$i0$!sy$O2SB_QA_Q7LQB_QAc!s/'f!s/'i!s/'l!s/'oQ5vQB_!$TV0SB`O4SBaeQBaQ7GQ6@Q6@Q?fQ1yO2SBbQ5pO2SBcQBcQ6@Q!s7$p-0f0!sM+p-0f1g03o1SBd!/~8%5iQ1=Q5pQ!+zO'!$X@$N!$X@~!$X@ZL!$X@1L!$X@1L!$X@1LO!$X@TL!$X@'L!$X@'L!$X@-L!$X@,f1O2f0O2O1f!-mb$3d1si3e1kn200112U00012113d13ei3f1a!s?%3f!s?&2U12!&/d$fSBeQ5i!x#%Q5i!wz%!$WY$O4!+~w+SB!yP%c!sS7vQ52O4Q4eO4SBg!sN=x!s{4h!s{@8!s{+i!sN=nQ54!sN+j!sN@e!sN+k!tF@E!sN+l!sN<8?!uC4m!sS=D!sS4n!tx?3tO4Q4aO4SBo!tx?4[!tx+p!sv@V!sv+q!~D$cO1SBrO3SBsO3SBtO3SBuO3SBvO3SBwO3SBxO3SByO3SBzO3SB{O3SB|O3SB}g0406SB~Q5e!#Hq3!#Y$%!#>H+N!#HR[h!#HD&!#kU@hQ64Q!/a$'!/a&>!#7z&!$CR$GQ5eQ2}O2!/a:+O2Q!#4QCI!#4Q~!#4QZG!#4Q1G!#4Q1G!#4Q1G!#4QUG!#4Q'G!#4Q'G!#4Q-G!%&W-C0!/Q38O2SC1eQ!s&'7GQBcQBeQBgQB|g041VSC!0dP%!0ak$!/OM%9zf!-}K&9zO2SC3!z9D!yzA5Q9OQ<!&BI'!yK<!6Ez+3M!/gT,C4Q8!5`m+!$HA$C5Q1t!$aR+71!#Z]1C6Q8dQ!0\;&C!t'%dQ6}!$b0-6~!s\38!t8$!0_X/C9Q34!sZ-t!sZ3:!#Tn&dQ!0^[&C;!sT'y!t>0z!sb3<!s\$!/L4%C=!sN'u!s\0v!s\3>!#x9BdQ!0^$&C?!v@'!$^c-Q73!sz3@!#VT%!#Kg;!#V`,8dQ!0cM&CA!tt'q!u&0r!t-3B!#W>;8d!#Qm,!sz$CQ1p!sr-!/#02CD!#Wr/8d!~U,!sf%!/y+$!sf+x!sf3F!%bm%!#zZA!#6MU!-+p$9QQ@LO3SCG!$G?552O2O3SCH!#6qH!sc$CHQ<dO!#X},CG!t0&I!#72C!#Mb$Q1!$v-&2Mf0!'fj$CJQ!-V$$2O2SCK!#H8'CK!}6$!s1$J!sQ&L!#W8%!+mC%2sp!+_n~!+_nF!s+$!+O-%i3g!/it'!#M,$gi3h!s9+!#M:$hi3i!s9+!-`k$ii3j!s9'7!#Kz$ji3k!s9+!,V4$ki3l!s9+!,VA$li3m!s9+3!s9$mO:!#:p>C0!$CW$CM!-_D-O2SCNeQ!s&'!#7I+hQB{QB~Q54!#>5}<p!zBH<p!#>5T4!#>5%4!#>5OC0!-[+8O2SCOeQ!s&'!vE,iQBzQ!#:c29!#:c'C3QC4QC5QC6QC7QC8QC9Q!#7W'C;QC<QC=Q!#6OCC?Q!#5wOCAQ!#5G=CCQ!#4q1CEQ!#4C}!#4588!#45$P!#45NP!#45'!#4#U!#3u'8O2SCQ!#3u+Q!#3u$!#3j~!#3jepB213g!s+$h!s+$i!s+$j!s+$k!s+$lp!~gCCM!-SB-O2SCReQ!s&'!{=,jQBy!{=+p,!-jH&!{>&s!{>~!{>~!{>W!-jCB!zV%=:!#;e+!,VSQ=!#BR$KQ=<!zD%!,VG~!,VGX!s+$!zCo!#6g%nO2SCS!-2O-O2SCTeQ!s&'!zN,kQBx!zN5f!zN~!zN~!zN_!0#CC!#6c$i!zN\9!0@:$KQ9k!zN~!zN~!zNVCS!-+Y-O2SCUeQ!s&'!zC,lQBw!#>&3F!#>&~!#>&~!#>&~!#>&3E!#>&$V!#>&NV!#>&gEO2SCW!#>&+W!#>&~!#>&~!#>&XE!{=0XeQ!s&'!{=,mQBvQB~Q3t!#I`}={!xiH={!#I`S3t!#I`$3t!#I`R!,qP7O2SCYeQ!s&'!vE,nQBu!vE$V!vE~>4!vEH>4!vEU!%KP%3V!vETD!vE:ZeQ!s&'!vE,oQBt!#=@3!,lv$>9fs!,cX&9O2SC[!#`ef!#3h$>>O2SC\!#`pM>>!#`p-]!#7_~!#7_~!#7_N>!+t-H0QC\!#>{X>!$?{%Q>2!v~$!#>{~!#>{~!#>{Q!,P%,O2SC^eQ!s&'!{~,pQBs!#>{2!,OC$!#>{~!#>{~!#>{{!%'9'!zlGBF!#>ef4[O2SC_!#>e+_!#>e~!#>e~!#>eW!,IB,O2SC`eQ!s&'!{#,qQBr!#8#4W!#8#'C[Q!#6D~!#6D~!#6DQ6!#6DG5!#6D\8!#6D&7!#6D~!#6D~!#6DWV!#6D/aeQ!s&'>|!zC%!,'s<g042aSCb!t'&C0!$%W%BfQB}O3SCcO3SCdeQCdQ5sQ5x!$%L$CeQCc!$S]$Ceg043gSCfQ1Pg044nSCgQ4]!s%Q8JO1SChO1!s$?SCiQ68Q7LQ2sQ2v!s/N!s\+68Q5vQ2s!#}i2SCjQ7LQ1?Q?fO1Q9rQ?f!0M[,Ck!sD6z!,{B$!s<'!sJ8w!sJ1!s<%87!s<8:!s<8@!t4?!tB78G!sn8C!s<8K!&Fo$!s<&!$$w<SClg046BSCmQ2aQ?hQA<Q6?Q!$'j~!$'jVH!$'j1H!$'j1H!$'j1HO!$'jEO2QB`O5O7Q!{u%ndQCng047Np,2fxQ1PQCgQCiQCjQCl!v;&B`p+06K!v=~!v=VI!v=2I!v=2I!v=2I!v=GSCoQ7M!$/&+I!$/&'I!$/&'I!$/&-I!$/&'Q2!1Lz%6JQ2dg048YQ7oQ2eO1SC!vE$?fQ7U!%mk$!s4%?b!s/'[!sF-`!sF+7UQ4a!s40b!s40c!s40d!s4+8O!s/'M!s/':!s/'7!s/'K!sa,7Z!so/7[!s40\!s40]!s40!uA,7TQ7qQ7y!}P%?fQ8>!s@'!ur'?]!s`-!u1,?^!s/'_!sF'n!s8'`!s/'a!sa-i!tQ0j!so,c!s/'dQ5v!~c%3!s$aQ5vg049bSCqO1QChQ!&1%2mQ1!1vpR!s%-3>!#8s@!s$'SCrO1SCs!&2R5uQ!s=8~!s=880!s=91!s=92!s=93!s=/!&2X'!&2G'!&267!vD%Cr!uD%t!se,!&22&A:!s\34^Q!sO-!%w=3!sB8_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=87V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9!wR97!w697!w697!w697!w697!w697!w697!w6:f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=%!&:>>!s$c!tB$[QA^!s/'b!s/'e!s/'h!s/'k!s/'nQ5vQA[!#6&0Q5v!$Up%A!#O|$!sJ&Q!$V0$BcQ?fO2SCuQ5i!s4%QBqQ8K!un%!s=0p!,5~'!s=0oQ8G!s=6n!1Ec+!sB4m!sB>lQ8@!s=6kQ8:!s=6jQ87!s=6iQ7w!s=6h!tF>gQ7z!s=6!#H>+4Q5vQCu!#:%=9SCvQ?0!#M%&sQ6@g04:hSCwQ5x!,NB$2SCxQ5iQ!s9,Q!s[$O4SCy!#L&%xg04<1!#CG+68!#CJ%!#Fe4Co!#D5%SCzQ!,ON&8QCyO3dQ69g04=2SC{Q16f0O1Q16f1O1Q!,<y%6f2O1f1f0!0rc+4=PSC|f3f2O2Q!s/$!'6D$C}!$@;$!$c?%C|!3?'%!s/$0O!/8A&6f3O1!sA$!-n&&C~QC}!sB&4O1!t$$!sB&g04>:f2!tO%f0n20!$^6&12!s-%0i3n2b!+r6$ni3o2b!+Z/$opB012WSD0Q!uR4C~pB113n!s+$opB1!sO$1f0Q1<Q2cQ2iQ2aO1SD2!#i3%2a!$|x&QC|!sK%!uO$Q1<QD2O2O3d!-nc$3>f6f5f4f3f2Q9yQCeQCc!s+$!#Q_&!$P5$L!$P5~!$P5ZJ!s6,H!s62L!s62M!s6'!$P5RJ!#H1'J!#H1'J!#H1-JO1!$P5+D3f0O3i3p1l!xC$pf1QCf!{\7zO7f0O6ON!1aE-g04>^SD4QD3g04?cQCvO1SD5!{4$1ZQ2rQ2IQ2sQ!7Sq$4@gg04AoQ?hg04C7O2QD!&^I$2vO3SD6!xq$!1aJ,N!1aJ4!tD%D:SD7!$eR%KQD3QCvO4!1b{:L!#Jg%K!1b{3iQ9p!u2%E>!u2&8O2O1g04F@SD9QD3!s_$g04GG!sG&:O3!1cT%O2!#\2$!1c#$!1dU/D4!zF&M!zF~!zF\K!zF2K!zF2K!zF2K!zFVK!zF+K!zF+K!zF/K!zF0;Q!yL0!xy5O!xy8Q!xt+LQD;!xt@!2#4%6L!xt:;Q!xj%QD9QD;!sy&!x[9Q!1j0E!3|>%6!3|>86!3|>E6!3|>D!z'2O!z'~!z'\M!z'2M!z'2M!z'2M!z'VM!z'+M!z'+M!z'/M!z'0<!z'CQ!z'BNQD<!z'@!2}K%6N!z':<!z'/<!sy&!z'3!xJ0P!xJ~!xJ\N!xJ2N!xJ2N!xJ2N!xJVN!xJ+N!xJ+N!xJ/N!xJ0=QD5f1!xJ6g!#A~$!xP&R!xPBOQD=!xP@P!xP&O!xP11!xP'=!xP/=!sy&!xP1!#3MF!4%t%6!4%t86!4%tE6!4%tD!y{+R!y{~!y{\P!y{2P!y{2P!y{2P!y{VP!y{+P!y{+P!y{/P!y{-QD5f3!yx86!yx-U!yxB!&[h&S!w:~!w:\Q!w:2Q!w:2Q!w:2Q!w:VQ!w:+Q!w:+Q!w:/Q!~70>!}E@S!|6&R!|61!,iG&D>!}E/>!sP%!}E3!x>57!x>-V!x>BS!x>&T!x>~!x>\R!x>2R!x>2R!x>2R!x>VR!x>+R!x>+R!x>/R!x>0?!x>@!34G%6!34G15!x>'?!x>/?!sP%!x>0!#6[F!43E%6!43E86!43EE6Xf1O2SD@!#6^?!yl29!yl$!sZ3!yc0V!yc&W!yc~!yc\U!yc2U!yc2U!yc2U!ycVU!yc+U!yc+U!yc/U!yc0A!yc@W!xV&V!xV1!,t`&DA!yc/A!sP%!yc1!wb/W!wb&X!wb~!wb\V!wb2V!wb2V!wb2V!wbVV!wb+V!wb+V!wb/V!wb0B!wb@!3>%%6!3>%19!wb'B!wb/B!sP%!wb-!~EG!496%6!49686!496E6!496D!y5+Y!y5&Z!y5~!y5\X!y52X!y52X!y52X!y5VX!y5+X!y5+X!y5/X!#B&-!y2?[!x#&Z!x#1!,~\&!w-%[!w-~!w-\Y!w-2Y!w-2Y!w-2Y!w-VY!w-+Y!w-+Y!w-/Y!}=0C!|W/C!vu%!|W0!wJ9!3Fr%6!3F[$SDD!wM+=Q2i!$&n$DE!sH,O4SDF!-[q'!s{/!sa3!x0+\!x0~!x0\Z!x02Z!x02Z!x02Z!x0VZ!x0+Z!x0+Z!x0/Z!x00GQCp!x0+G!w9%5vQCqO1!x5D!2WV%6!2WV1>Q!x&%!2WV&!#57$ef0O1QDFQD0Q!#k|'fQDE!#kt&e!#kt2f!#kt+E!#kt/!#6G&\!sM$eQ2bg04HJSDH!s7%O2dO3SDIQDEO3Q9yQ1=QDE!sY$!u?9_!u?&!86S$SDJ!uB+@f0!s?,O4i3q1bpB013qf1Q2ff0O6!s{;!4F0%6!4F01?!#8p%!4F0&g04Hm!#9eC!3NM%6!3NM86!3NME6!3NM?SDKf@Q?!|k2!u~-!t7&!89m/!#ER&@!-Cj$DLQ2pO3SDM!tO1gfB!#La,!8:65SDNO2f0Q?2QDMQDN!wy&!sV%_!7bB$1=!su%f0!t3$!wJ%p+05GQDLf8Q2hQ5s!#m+$Q2hQ7L!tR$\Q15Q3MQ2bO3!s:&3j!sC01NQ2kO1!sH/!s?,y!s?:1R!s?13m!s/'xQ5vQ2r!}f3SDO!#_e$O6!v:%f:f1g04IGf1QDOQ2uQ69f0O5O2i3r2Hr!uV$!s+$20!'21%!#?{$DKO2ei3s3Hms!{t$!s+%>i3t4__rc!s4$t!se$si3u4Hinv!s4$u!-V1$n211100001012!#w<%!sF$>i3v3Hf!tH%v!sSEw2H!'QF$w!sRC!yx%!sL'0!sL-122000i3x1e!u-$xi3y5Hacc!uK%yi3z4Hac!uK%zi3{4Hso!$K1${i3|3Hfb!s3$|i3}3Hv!s3%}i3~5Hpin!sk%~i404Hsc0pB2140i413Hs!sx$4!#yj$?!tn$_!u<A2!+[@$@!ubB@!s+$C!sLBC!s+$D!sLBDi423H!+\R$42!v]7!sS,4!#|9$E!sLA3E!uA$^!sLA2!+^%$F!srBF!s+$I!sLBI!s+$J!sLBJi432H7!u@$3!u`B!~Y%K!sxBK!u@$]!u`B]!sR$L!srBL!s+$N!sLBN!s+$O!sLBO!s+$P!sLBP!tl$\!y7A2!'[C$Q!sL?213Qi443AMS!{X$4i453AMW!s3$5i463AMP!s3$6i473AMH!s3$7i483AMZ!s3$8i492A!sL%9i4:3AP!|Z%:i4;3AP1!s3$;!s+-:!sR'<3C96!s3$<i4=4C18!s`%=i4>4C1!%@2$4>i4?4C104!s4$?i4@5C59!1%=$4@i4A2_H!xi$A!s+$8!v[+0!v[8Q!sL$7!sLH6!wOB!sL%5!sLH4!sL?2!sL'Ai4B3SSZ!s3$B!t#Ci4C3SS!ut%C!sSED3SS!yR$4D!sSEE3SSW!sS$E!sSEF3SSS!sS$F!sSEG2TB!sR$G!sREH3RTC!sS$H!sS=i4I2S!zY%Ii4J4Hfl2!sZ$Ji4K4SL19!s4$!~s+1!xb4i4L4Hfl1!sN$Li4M4SL18!s4$M!y@A4Li4N4SL1!#4M$N!t2=!sT'O4SL16!s4$!~mB4Li4P4SL15!s4$P!sTEQ4SL!+m~$4!~W@!sT%R4SL!#97%R!sTES4SL!-%b$4S!tXET4SL!,i}$4T!t&EU4SL!-'+$4U!t&EV3SL!xA%V!t%EW3SL!x8%W!sSEX3SL!x7%X!tUEY3SL!x6%Y!sSEZ3SL!x5%Z!sSE[3SL!x4%[!sSE\3SL!x3%\!sSE]3SL!x2%]!v+E^3SL!x1%^!t$E_3SL!s3%_!sSE`2SL!s2$`!sRBJ!sX%!sL+!|d9Ai4a2M!#63$a!sxA3Qi4b2M!#62$b!sREc2M!#61$c!sREd2M!#60$d!sREe2M!#6/$e!sREf2MF!sR$f!sREg3Hfl!sS$g!sSEh3Hfs!sS$h!sSEi2Hz!sR$i!yP?!#?9$j3P3!yP%ji4k3P3!wn%k!x6A3Qi4l2P!s_%l!z^A3Qi4m3P!$pB$4mi4n3P2!}D%n!uBEo3P2!}D%o!sSEp3P2!}D%p!tbEq3P2!}D%q!t$Er3P2!ud%r!sSEs3P2!ve%s!tUEt3P!#;<%t!sSEu3P!#;3%u!sSEv2P!t#%v!u%Ew2P!#3s$w!sRC!sF?!yi%x4UIN!}A%xi4y4UPV!t&%yi4z4UHD!s4%zi4{4UST!uF%{i4|4UST!w'%|i4}3US!s3%}i4~3US!sN%~!$Hp+!tX$7i505ub_S8i51!s/$1i528ub_strm1i53!s2'8i546ub_hd2i556ub_pv2i566ub_inpn30!{R,71150151152153154155156i572UBpB2157i583AM!s3%8i593Kh!}W$59i5:3Kw!s3%:!|VD5;3Kwr!sS$;!sSE<3Kin!sS$<!sSE=3Khl!sS$=!sSE>3Kp!sS%>!sSE?3Kw!sS%?!x~D5@5Vwr!3l3$5@i5A3Vti!s3$Ai5B6Vinlen!s6$Bi5C3Va!sC%Ci5D3Vn!s3%Di5E3Vhw!s3$Ei5F3Vih!s3$Fi5G3V!#Y9$5Gi5H3Vsl!s3$Hi5I5Vlo!#Vf$5Ii5J4V!#VK%5Ji5K7Vhshift!s7$Ki5L6Vhmas!sU%Li5M3Vh!sq%Mi5N3Vh!sa%Ni5O6Vw!sP+Oi5P3Vp!sP%Pi5Q4Vwsz!s4$Qi5R3Vw!sA%Ri5S3Vw!sk%S!#tIBfEQ2cf!3HY5f!3HVBf!3HS5SDP!#t@-e!tLG!#ek$aQ2bQ!#ef%aO2dO3Q1=e!tg5DI!s>-!#b51!8}#/!ss$5Q1\!ss$O!8Dc%!tn2i5T4Lil!yY$5Ti5U4Lai!s4%Ui5V4Ln!s4&Vi5W3L!w`&Wi5X3L!w$&Xi5Y3LIN!s3$Yi5Z5Lstrm!s5$Zi5[3LHD!s3$[i5\3LPV!s3$\i5]2LW!s2$]i5^2LS!s2$^i5_3Ls!{'%_i5`2Hc!{f$`i5a3Hlt!s3$ai5b2HL!s2$bi5c2HK!s2$ci5d2HW!s2$di5e3HRI!s3$e!|_$d!un$Vi5f4reg!#3?$fo").
Qed.

(** after the first call: high_water = curr + init *)
Lemma hw_fin1A : forall regs m s init curr,
  RI m s -> CSTL s -> getr regs 2 = zw (sp + -320) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  getr regs 20 = zw (S + 5952) -> getr regs 8 = zw init -> getr regs 9 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x9a8)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word)
                    (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6a_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s init curr HRI HK H2 H18 H20 H8 H9 Hi Hc. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM. fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false] [RVal (ELit 0)]
      [(2, EAdd (EVar 33) (ELit (-320))); (18, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (20, EAdd (EVar 32) (ELit 5952)); (8, EVar 34); (9, EVar 35)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; curr] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    replace (init + curr) with (curr + init) in Hms by lia;
    exists R; split; [exact Hms|];
    split; [apply RI_high_water; [exact HRI | exact HK] |]; split; [regkeep Hfr; exact H2 | fr_weak Hfr]
  end.
Qed.

(** after the second call: high_water += init *)
Lemma hw_fin2A : forall regs m s init,
  RI m s -> CSTL s -> 0 <= ds_high_water s < 65536 ->
  getr regs 2 = zw (sp + -320) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  getr regs 20 = zw (S + 5952) -> getr regs 8 = zw init -> 0 <= init <= 258 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x9f8)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word)
                    (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6a_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HK Hhw H2 H18 H20 H8 Hi. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ => cellS Hz dsl_high_water C5944; unfold cell in C5944 end.
  fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false; true] [RVal (ELit 0); RVal (EVar 35)]
      [(2, EAdd (EVar 33) (ELit (-320))); (18, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (20, EAdd (EVar 32) (ELit 5952)); (8, EVar 34)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; ds_high_water s] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [apply RI_high_water; [exact HRI | exact HK] |]; split; [regkeep Hfr; exact H2 | fr_weak Hfr]
  end.
Qed.

(** high_water's whole block: fill_window_high, from f + 0x8ec to the epilogue *)
Lemma hw_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSA regs ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m' s6a_rom)
    /\ RI m' (fill_window_high s) /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HX HL. open_fw. open_wf HW.
  unfold fill_window_high, WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [Hlt|Hge].
  2: { destruct (hw_doneA regs m s HRI HW HK HL Hge) as (R & Hms & A2 & Hfr).
       exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr]. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  - destruct (hw_call1A regs m s HRI HW HK HL Hlt C1) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A20 & Hfr1).
    set (init := if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
                 else ds_window_size s - (ds_strstart s + ds_lookahead s)) in *.
    assert (Hi : 0 <= init <= 258 /\ ds_strstart s + ds_lookahead s + init <= 2 * ws).
    { subst init. destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia. }
    rewrite (wrap32_id init) by lia.
    destruct (hw_memsetA R1 m s (ds_strstart s + ds_lookahead s) init (addr! (AddrA.f_fill_window + 0x9a8))
                HRI HW HK HX A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & Hfr2).
    symex_pc_lit_in Hms2.
    destruct (hw_fin1A R2 m2 _ init (ds_strstart s + ds_lookahead s) HRI2 HK2
                ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
                ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HRI3 & B2 & Hfr3).
    eexists R3, _. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact B2 | FillWinF6aC.fw_chain].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    + destruct (hw_call2A regs m s HRI HW HK HL Hlt C1 C2) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A18 & A20 & Hfr1).
      set (init := if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                   then ds_window_size s - ds_high_water s
                   else ds_strstart s + ds_lookahead s + 258 - ds_high_water s) in *.
      assert (Hi : 0 <= init <= 258 /\ ds_high_water s + init <= 2 * ws).
      { subst init.
        destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s));
          lia. }
      rewrite (wrap32_id init) by lia.
      destruct (hw_memsetA R1 m s (ds_high_water s) init (addr! (AddrA.f_fill_window + 0x9f8))
                  HRI HW HK HX A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & Hfr2).
      symex_pc_lit_in Hms2.
      destruct (hw_fin2A R2 m2 _ init HRI2 HK2 ltac:(dsred; lia)
                  ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
                  ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                  ltac:(lia))
        as (R3 & Hms3 & HRI3 & B2 & Hfr3).
      eexists R3, _. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact B2 | FillWinF6aC.fw_chain].
    + destruct (hw_skipA regs m s HRI HW HK HL Hlt ltac:(lia)) as (R & Hms & A2 & Hfr).
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr].
Qed.

(** * The epilogue: the saved registers back, sp += 320, ret *)

Definition fwCE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrA.f_fill_window + 0x14c))] [].

Definition restoredA : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Lemma epiA : forall regs m s,
  RI m s -> getr regs 2 = zw (sp + -320) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom) (mkst R ra m s6a_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r restoredA = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HFs & _ & MF & _). unfold FillWin6aA.FWSA, FillWin6aA.fs_list in HFs.
  cbn [FillWin6aA.slots] in HFs. open_slots HFs. unfold mapped, FW_STK in MF. clear HRI HROM.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCE 20%nat NoDirs
      [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39);
       RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
      [(2, EAdd (EVar 32) (ELit (-320)))]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
       (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)] NoRegions
      [sp; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
       bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21);
       bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
       bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] NoVals F0 F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [let A := fresh "A" in symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|];
    repeat match goal with
           | |- _ /\ _ => split; [let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A end;
                                  exact A|]
           end;
    fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
