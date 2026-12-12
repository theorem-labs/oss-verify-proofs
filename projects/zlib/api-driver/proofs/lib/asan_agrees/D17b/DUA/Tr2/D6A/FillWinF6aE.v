(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aE.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aE. *)
(*                            's D6A/FillWinF6aE replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the insert loop (f + 0x620: ins_h,
   prev[str & w_mask] and head[ins_h] each behind its shadow check; the twin of FillWin6uC.il_exit / il_step /
   il_loop) and the loop test (f + 0x758: back to f + 0x144, or out to f + 0x8ec; the twin of
   FillWin6uC.cond_run). *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aE () := KReplay.lz_vm "#%,TC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A:FillWin6aA2RI!sxr4CSTL!szg;!sz&F6aD6LREGSB!wE25Logic2eq00C8!w=UPropExec4getrK!xkD!z$>1Z!yy/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC!z:r<ds_lookahead!wB83and00C56Stdlib6ZArith6BinInt1Z2le!vS@1!u$s;cs_avail_in!t&s7ds_strm!ud>t!sB<3pow!xQZ!{m&Mem5fp_sp!|jg6Segs6a8s6a_segs!~br6FW_STK!ugd4fp_S!vr=add!t1Y8DSLayout8dsl_SIZE!tyhW!t\cp_window!ui=mul!{>s9ds_w_size!z_hPV!u|b6p_prev!t[hHD!t[ehead!#6Xvhash!w=i7fp!#4H$!ubd!sl^Z!{''z!|ak5fp_IN!t]b5zp!#8Zh6ZIface7arr_lenI!#:v>0!yFs8cs_input!t#g!w$'!uL$wf_wsr!wrhwf!tlwhsr!s}s5wf_ni!wjs:cs_next!#?ai!u#3ai!s|s8wf_inlen!#9Hw!#:g$!#Bbuprev!s~w!#86i!#3-%3arr!ttwwrap!#Lu9x00I!}~U4LibA5ExecF7mstepsF!#Meamkst!#E{m7s6a_rom!#T&;4bool00C!sF<andb!#B1<ltb!wos=MIN_LOOKAHEAD!tg=neg!tg>eqb!#HfrLREGSA!#8<X9!#Pz$Tac6reg_in!#U;qC3fwkK!xSA2!v/r9am_bounds!#ZVU!t#&6U!sw+uA6ub_pre!#Rr=6modulo!#Rv?3!y'=di!#G@d3z!}Wi!#[<-FWSA!szr3FWL!ubY6MemRel6mapped!vk=sub!t/`9!s7$_ou!vms2LFC!#Yf7notK!#bbB!|3s5slot!#Uyr8fl_list1!s~z2!xG`4cell!w/<3nat!#a#3!sE21I!#aF<!#fCr6SHW_!#fGs3SHW!syg8RtCellsA9rt_c!s0$!s}c5AUB218Ck6aStmt<ck_tabs_shz0C;!t&a7ShadowA4!sso3shz!src6StackA8stk!u_%!x]gDeflKitA6a4rw!#=ih!#8d0AM!vbd!#Tw$A8amem_rng!swk:HIGHMEM_LO!#`Gbdsl!#Y2$!~S75proj1!t1b;!t1$calars!sqg!#N^$A!sqb9dsl_prev!sohheadA!#[6a;z!vFd!sq'9zsl!#Yl%!xE76eq_in!#?D<7add_0_r!tTb<zsl!#o:+!#D%b9apart_get!sqd:fw_regions!#I+<prod01!t:d8fp_!u0$C4!w4&9micromega;ZifyClasses;rew_iff_rev!w{3Peano2l!siC5mkrelI!#=s?!#IT=of_na!#rf34Znat5Nat2Z6inj_lt!#x}72eq!#y]-!vk3list01I!u65:ZM!uA,!t?$!w'$!$$>=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#SHA1!sxA=!sx0C!xo<4find!#X#;6lengthI!~uA0!~ud5!~r&!t5'5Lists7ListDef3nth!#@_rhide!#_e8or!#INthidden!#3s;8ltb_spec!w/<8BoolSpec!#4a=8eq!slB7reflect!uWi!#[9,K9fwf_fact!#=BV!#c@,3!#DEf!#Hz%9s!s-$_of!udg9CalleeF6a<win_shad_rngK!zr:6Forall02I!#QuX!#`2$8sidecon!|r\!sn+c_deno!#>kY!#ah+3mkE!#34;3app!#;;A2!tOc6NoVals!#3xc3fam!v'dF0'K!xMi1K!$Ac?5Instr;branch_!sX$5!tHY!$8w,4e!#;I$!sni2!v$j!uNk3!snj:!w`T2!tHj;!snj<!#><59SatDivModCZ_div_nonneg!s,&!#9Y;>pow_pos!sNC:pow!sJ'!tKBmod!tK1!#FI?2!#F'E8!#C~D2!#C~H3C!wHc2ed!#3lb=symex_read_le!#Qx78!#Qx$_r!wW<9mod_small!#RE<div_mo!#Rf<=mod!xk$boun!sMBneg!sM25!vu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#@f;:comparison!#AV=7!sL%e!#PFA9and_morph!sOB6eq_iff!wX9!#Qr$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#RpDappK!#JV?!#Q,/!|5E5Psatz06!sOK!sxL4!}{>3Pol!#NyE!sp&5!sOK7!v8N1!sRN3!#5$?3!#5$E7!#4]H!#ROE3!sIE5!t_F5!smE7!smF3!#N@75False!$-:`3rdn!#v^C1!$]8:?!s<26BvBase=bytes_le_to_Z!#Jsg!#Kq$Sym6sh0_rd!#hF<2!#:&c6szwrap!#GacA!sn%32_u64_zero!#LsB1!#L'_9scs!#L+h=!t^%_of_rev!#`H73an!#cn[!t7,7pins_okI!#CHh0!#?ndvv!uJc8vb_goals!$5{e;Lmatch!$?d%b_range!s~r2wb!txsp!txzpb!xOd3vf!ztd8f!xP'!{ecrg!so$!#XJ_6!#nR$00K!slg!#41`7flat_ok!#XI<snd!t0`6sok!t/@fs!#5Uc8!w]&!#`2a6acc!#tqX!sk-<rng_acc_litZ!#?4D4!urY7!ur%F7accs_ok!sla8run_acc!$5Yr4fwC!$Bjc;entry!$r|$!u]a<symexF!#nD%!{;_9sym!$t^%1!~jas!uT$!$LFW!t]8!#d}`3ru!$[>>N00!$rG@;bv_unsigned!sPA5bv_eq!#4j`reg!{b]!wG+_reg!#8gdchang!#Xbd7sr_pins!uJ`5sr_i!#7\ainv!vyc4s_pc!sh`9mem!#GG^!v-+_log!$$^9x01!#\i;tra!wQb6sr!$-I\!y,,:!$QF$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Local Ltac fo_acc_pre := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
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
Local Abbreviation LREGSB := (FillWinF6aD.LREGSB S sp).
Local Abbreviation ILREGSA := (FillWinF6aD.ILREGSA S p).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).
Local Abbreviation RI_ins_h := (FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation RI_updPV := (FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).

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
Local Ltac open_fwx HX :=
  let H := fresh "HX" in pose proof HX as H; unfold FillWin6aA.FWX, FillWin6aA.fx_list in H;
  cbn [FillWin6aA.slots] in H; open_slots H.

(* a read of a window / head / prev element through its cells fact *)
Local Ltac cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?f ?i =>
      match goal with
      | Hc : cells sg m ?P ?st ?w ?N f |- _ =>
          eapply (cell_read_at sg m a w (f i));
          [ replace a with (P + st * i) by (rewrite ?szwrap32_small by lia; lia); apply Hc; lia
          | symmetry; apply Z.mod_small; cbn -[wb pb]; first [apply wb_range | apply pb_range] ]
      end
  end.

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

(** the insert loop's invariant (FillWin6uC.ILINV's) *)
Definition ILINV (s : deflate_state) (str : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str /\ ds_insert s = ds_strstart s - str /\ 0 <= ds_insert s
  /\ 0 <= ds_ins_h s < 2 ^ 31 /\ 0 <= ds_lookahead s
  /\ ds_strstart s + ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

(** one pass of the insert loop (FillWin6uC.il_next's) *)
Definition il_nextA (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  let s3 := set_head s2 (arr_set (ds_head s2) h (wrap16 str)) in
  set_insert s3 (ds_insert s3 - 1).

(** insert = 0 at the loop's head: straight to the loop test *)
(*                   (proof only): side-goal shapes that cost 5-8 s each in the closer sweeps (fwa_lia's div/mod tries
   over every hidden fact), proved once from HAM's band (LayoutA.amem_rng: LowMem or HighMem below 2^47) *)
Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  end.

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

Lemma il_exitA : forall regs m s str,
  LREGSB regs -> ILREGSA regs s str -> ds_insert s = 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m s6a_rom)
    /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str HL HI Hz0.
  pose proof HI as (I6 & I12 & _). rewrite Hz0 in I6.
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31).
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 4%nat [true] NoReads [(6, ELit 0)] (@nil (nat * Z)) NoRegions (@nil Z) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    (*                   (2) (proof only): run branches one element per sentence, last first (count        0 accesses, 0 stack-region goals, 0 side conditions; 0 = one sentence) *)
    6: fo_acc.
    5: fo_sok.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|];
    split; [regkeep Hfr; assumption | fr_weak Hfr]
  end.
Qed.

(* the pins at the insert loop's head: LREGSB's and ILREGSA's (EVar 41 insert, 42 str, 46 lookahead, 44 hash_shift,
   45 hash_mask) *)
Definition LPI : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180)); (18, ELit 2147450880);
   (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (23, EAdd (EVar 32) (ELit 80));
   (24, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880));
   (25, EVar 32); (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128));
   (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
   (31, EAdd (EVar 32) (ELit 112));
   (6, EVar 41); (12, EVar 46); (15, EVar 42); (17, EVar 44); (14, EVar 34); (5, EVar 45);
   (13, EAdd (EShr (EAdd (EVar 32) (ELit 5932)) 3) (ELit 2147450880));
   (16, EAdd (EShr (EAdd (EVar 32) (ELit 128)) 3) (ELit 2147450880));
   (8, ELit 2); (21, EShr (EAdd (EVar 32) (ELit 120)) 3); (22, EShr (EAdd (EVar 32) (ELit 112)) 3)].

(* one pass's reads: ins_h's shadow, window[str + 2]'s, ins_h, window[str + 2], head's field shadow, head, head[h]'s
   shadow, prev's field shadow, head[h], w_mask's shadow, prev, w_mask, prev[str & w_mask]'s shadow, insert's
   shadow *)
Definition ILR : list (option expr) :=
  [RVal (ELit 0); RVal (ELit 0); RVal (EVar 43); RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2)));
   RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48);
   RVal (ELit 0); RVal (EVar 35); RVal (EVar 47); RVal (ELit 0); RVal (ELit 0)].

Local Ltac run_il s str X dirs :=
  let pins := eval vm_compute in LPI in
  let rdv := eval vm_compute in ILR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 31);
       (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s;
       ds_lookahead s; ds_w_mask s; pb (ds_head s) X] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_il m s HRI HK HL HI HIV :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P23 & P24 & P25 & P26 & P27 & P1 & P30 & P31);
  pose proof HI as (I6 & I12 & I15 & I17 & I14 & I5 & I13 & I16 & I8 & I21 & I22);
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C120 := fresh "C120" in let C88 := fresh "C88" in let C112 := fresh "C112" in let C5932 := fresh "C5932" in
    let C128 := fresh "C128" in
    cellS Hz dsl_head C120; cellS Hz dsl_w_mask C88; cellS Hz dsl_prev C112; cellS Hz dsl_insert C5932;
    cellS Hz dsl_ins_h C128;
    unfold cell in C120, C88, C112, C5932, C128;
    let Hwin := fresh "Hwin" in let Hhead := fresh "Hhead" in
    pose proof Hz as (_ & Hwin & Hprev & Hhead & _);
    unfold dsl_windowA in Hwin; rewrite Kwl in Hwin; unfold dsl_prevA in Hprev; rewrite Kpl in Hprev;
    unfold dsl_headA in Hhead; rewrite Khl in Hhead;
    assert (Hcw : cells s6a_segs m W 1 1 (2 * ws) (wb (ds_window s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj | ];
    assert (Hch : cells s6a_segs m HD 2 2 hs (pb (ds_head s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead); intros i Hi; symmetry; apply pb_get; [|rewrite Khl; exact Hi];
      intros j Hj; apply Hhb; rewrite <- Khl; exact Hj | ];
    clear Hwin
  end;
  apart 1%nat 3%nat; apart 1%nat 4%nat; apart 3%nat 4%nat.

(* the pass touches no frame slot: drop the frame's facts before the walk *)
Local Ltac il_trim :=
  repeat match goal with H : rdn _ _ (zw (sp + _)) _ = _ |- _ => clear H end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
  Z.div_mod_to_equations; lia.

(* a side goal of the pass, without fwa_lia's per-disjunction retries *)
Local Ltac il_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | symex_sok_auto | symex_store_auto | zcond_close | cells_rd
        | rewrite ?Z.mod_small by lia; first [cells_rd | sh_rd]
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(* lia with at most one of the hidden disjunctions (a separation needs one; all of them at once is 2^k cases) *)
Local Ltac hlia := first [ lia | match goal with H : hidden ?P |- _ => solve [pose proof (H : P); lia] end ].

(* a pass's end (FillWin6uC.il_fin's): the four stores (ins_h, prev[Y], head[X], insert) as il_nextA's four updates *)
Local Ltac il_finA s str X Y s1 s2 s3 :=
  lazymatch goal with
  | HRI : RI ?m s, HK : FillWin6aA.CSTL _ s, HX : FillWin6aA.FWX _ _ ?m,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev s)), Hhd : cells _ ?m _ 2 2 _ (arr_get (ds_head s)),
    Hhb : forall i, _ -> 0 <= arr_get (ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev s) i < 65536,
    Kpl : arr_len (ds_prev s) = _, Khl : arr_len (ds_head s) = _,
    HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (szwrap32_small (ds_insert s + -1)) by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : FillWin6aA.CSTL ds s2)
        by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia);
        apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhd
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                             (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : FillWin6aA.CSTL ds s3)
            by (apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]);
          replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply FillWin6aA.CSTL_insert; exact HK3|];
          split;
          [ repeat (apply FWX_write_other; [| lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; hlia]);
            exact HX |];
          split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|];
          split;
          [ unfold FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr
          | split; [| fr_weak Hfr];
            unfold ILINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end.

(* the pass's hash, update_hash's value, and il_nextA's three intermediate states named *)
Local Ltac il_post s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *;
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *;
  set (Y := Z.land str (ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= arr_get (ds_window s) i < 256, Kwl : arr_len (ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)));
    [ subst X F; cbn [fam];
      rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := set_ins_h s X);
      set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X)));
      set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str)));
      il_finA s str X Y s1 s2 s3 ]
  end.

(*                   (proof only): il_post one step per sentence (il_pre, then il_finA's steps il_s1 .. il_s19 word for
   word; each binds the hypotheses it needs by type, as il_finA's lazymatch does) *)
Local Ltac il_pre s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) in *;
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)) in *;
  set (Y := Z.land str (ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= arr_get (ds_window s) i < 256, Kwl : arr_len (ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2)));
    [ subst X F; cbn [fam];
      rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := set_ins_h s X);
      set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X)));
      set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))) ]
  end.
Local Ltac il_s1 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : regs_ok _ _ ?R, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|] end;
  rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
    by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
  rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
    by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
  rewrite (szwrap32_small (ds_insert s + -1)) by lia.
Local Ltac il_s2 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HK : FillWin6aA.CSTL _ s |- _ =>
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1 end.
Local Ltac il_s3 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev s)) |- _ =>
    assert (Hp1 : cells s6a_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hprev) end.
Local Ltac il_s4 s str X Y s1 s2 s3 Hp1 :=
  pose proof (cells_write_cell s6a_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
Local Ltac il_s5 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2) end.
Local Ltac il_s6 s str X Y s1 s2 s3 HRI1 HK1 := eapply (RI_updPV _ _ s1 _ HRI1 HK1).
Local Ltac il_s6a :=
  apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia].
Local Ltac il_s6b := intros x Hx; apply wbytes_grows; exact Hx.
Local Ltac il_s6c s str X Y s1 s2 s3 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ => rewrite arr_len_set; subst s1; dsred; exact Kpl end.
Local Ltac il_s6d s str X Y s1 s2 s3 Hp2 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
    subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
    destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
             (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s7 s str X Y s1 s2 s3 HK1 :=
  lazymatch goal with Kpl : arr_len (ds_prev s) = _ |- _ =>
    assert (HK2 : FillWin6aA.CSTL ds s2)
      by (apply FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; exact Kpl]) end.
Local Ltac il_s8 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (Hh2 : cells s6a_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                   (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s))) end.
Local Ltac il_s9a s str X Y s1 s2 s3 :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia).
Local Ltac il_s9b s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hhd : cells _ ?m _ 2 2 _ (arr_get (ds_head s)) |- _ =>
    apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; hlia); exact Hhd end.
Local Ltac il_s10 s str X Y s1 s2 s3 Hh2 :=
  pose proof (cells_write_cell s6a_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
Local Ltac il_s11 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                         (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3) end.
Local Ltac il_s12 s str X Y s1 s2 s3 HRI2 HK2 := eapply (RI_updHD _ _ s2 _ HRI2 HK2).
Local Ltac il_s12c s str X Y s1 s2 s3 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ => rewrite arr_len_set; subst s2 s1; dsred; exact Khl end.
Local Ltac il_s12d s str X Y s1 s2 s3 Hh3 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
    rewrite arr_get_set; unfold arr_inb; rewrite Khl;
    destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s13 s str X Y s1 s2 s3 HK2 :=
  lazymatch goal with Khl : arr_len (ds_head s) = _ |- _ =>
    assert (HK3 : FillWin6aA.CSTL ds s3)
      by (apply FillWin6aA.CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; exact Khl]) end;
  replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia).
Local Ltac il_s14 HRI3 HK3 := split; [apply RI_insert; [exact HRI3 | exact HK3]|].
Local Ltac il_s15 HK3 := split; [apply FillWin6aA.CSTL_insert; exact HK3|].
Local Ltac il_s16 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HX : FillWin6aA.FWX _ _ ?m |- _ =>
    split;
    [ repeat (apply FWX_write_other; [| lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; hlia]);
      exact HX |] end.
Local Ltac il_s17 :=
  lazymatch goal with Hfr : forall r : reg, _ |- _ =>
    split; [unfold FillWinF6aD.LREGSB; repeat split; regkeep Hfr; assumption|] end.
Local Ltac il_s18 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    unfold FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr end.
Local Ltac il_s19 s str X Y s1 s2 s3 :=
  lazymatch goal with Hfr : forall r : reg, _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev s) i < 65536 |- _ =>
    split; [| fr_weak Hfr];
    unfold ILINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] end.

(** one pass of the insert loop: back to its head while lookahead + insert stays >= 3, else to the loop test *)
(*                   (proof only): il_stepA's Qed (2.1-2.2 s) cut at its case split: one Section lemma per case,
   each il_stepA's statement verbatim with the case as a premise and il_stepA's proof with the other case closed;
   il_stepA from the two *)
Lemma il_stepA_brk : forall regs m s str, ds_lookahead s + ds_insert s - 1 < 3 ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str R30P HRI HK HX HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
  try clear Hfs. try clear MF. try clear MZ. try clear SSZ. try clear AMZ. try clear RTC. try clear TB.
  (* the hash as the run computes it, kept unfolded so lia sees one atom in the facts and the goals *)
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  pose proof (land_mask_range str (ds_w_mask s) ltac:(lia)) as HY.
  clear HROM. fwa_hide.
  subst s4.
  replace (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) with (ds_lookahead s + ds_insert s - 1)
    by (unfold il_nextA; dsred; lia).
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - run_il s str (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s)) [false; false; false; false; false; false; false; false; false; false].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        18 accesses, 17 stack-region goals, 33 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc.
    19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
    15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
    11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
    7: try symexF_acc. 6: try symexF_acc.
    5: fo_sok_pre.
    21: fo_sok_one. 20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one.
    17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one.
    13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
    9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (25 goals, the main goal included); the old sweep after them *)
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    all: try solve [il_close].
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3 s str X Y s1 s2 s3.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_s9a s str X Y s1 s2 s3.
    il_s9b s str X Y s1 s2 s3.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s16 s str X Y s1 s2 s3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
  - exfalso; clear - R30P Cont; lia.
Qed.

Lemma il_stepA_cont : forall regs m s str, 3 <= ds_lookahead s + ds_insert s - 1 ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str R30P HRI HK HX HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
  try clear Hfs. try clear MF. try clear MZ. try clear SSZ. try clear AMZ. try clear RTC. try clear TB.
  (* the hash as the run computes it, kept unfolded so lia sees one atom in the facts and the goals *)
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s) ltac:(lia)) as HXr.
  pose proof (pb_range (ds_head s) (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s))) as HhX.
  pose proof (land_mask_range str (ds_w_mask s) ltac:(lia)) as HY.
  clear HROM. fwa_hide.
  subst s4.
  replace (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) with (ds_lookahead s + ds_insert s - 1)
    by (unfold il_nextA; dsred; lia).
  destruct (Z.ltb_spec (ds_lookahead s + ds_insert s - 1) 3) as [Brk|Cont].
  - exfalso; clear - R30P Brk; lia.
  - run_il s str (Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s))
                (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s)) 0%nat (str + 2)))
                (ds_hash_mask s)) [false; false; false; false; false; false; false; false; false; true].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        18 accesses, 17 stack-region goals, 33 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc.
    19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
    15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc.
    11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
    7: try symexF_acc. 6: try symexF_acc.
    5: fo_sok_pre.
    21: fo_sok_one. 20: fo_sok_one. 19: fo_sok_one. 18: fo_sok_one.
    17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one.
    13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
    9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (25 goals, the main goal included); the old sweep after them *)
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [il_close] end.
    all: try solve [il_close].
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3 s str X Y s1 s2 s3.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_s9a s str X Y s1 s2 s3.
    il_s9b s str X Y s1 s2 s3.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s16 s str X Y s1 s2 s3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
Qed.

Lemma il_stepA : forall regs m s str,
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrA.f_fill_window + 0x77c)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x644)) : word)) m' s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ FWX m' /\ LREGSB R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s str.
  assert (R30D : ds_lookahead s + ds_insert s - 1 < 3 \/ 3 <= ds_lookahead s + ds_insert s - 1) by lia.
  destruct R30D as [R30P | R30P].
  - exact (il_stepA_brk regs m s str R30P).
  - exact (il_stepA_cont regs m s str R30P).
Qed.

(** the whole insert loop: fill_window_insert, from its head to the loop test *)
Lemma il_loopA : forall n regs m s str,
  ds_insert s = Z.of_nat n ->
  RI m s -> CSTL s -> FWX m -> LREGSB regs -> ILREGSA regs s str -> ILINV s str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x644)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m' s6a_rom)
    /\ RI m' (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ CSTL (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ FWX m' /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m s str Hn HRI HK HX HL HIL HIV Hbig.
  - destruct (il_exitA regs m s str HL HIL ltac:(lia)) as (R & Hms & HL' & A12 & Hfr).
    exists R, m. rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact Hms|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HX|]. split; [exact HL'|].
    split; [exact A12 | exact Hfr].
  - assert (Hnz : ds_insert s <> 0) by lia. specialize (Hbig Hnz).
    destruct (il_stepA regs m s str HRI HK HX HL HIL HIV Hnz Hbig)
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & HIL1 & HIV1 & Hfr1).
    rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    change (str + (MIN_MATCH - 1)) with (str + 2). cbv zeta.
    lazymatch goal with |- context [fill_window_insert _ ?s4v (str + 1)] => change s4v with (il_nextA s str) end.
    lazymatch goal with |- context [if ?c <? MIN_MATCH then ?s4v else _] =>
      change s4v with (il_nextA s str); change c with (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) end.
    set (s4 := il_nextA s str) in *. unfold MIN_MATCH.
    assert (EL4 : ds_lookahead s4 = ds_lookahead s) by (subst s4; unfold il_nextA; dsred; reflexivity).
    destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) 3) as [Brk|Cont].
    + exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|].
      split; [exact HL1|]. split; [rewrite <- EL4; exact (proj1 (proj2 HIL1)) | exact Hfr1].
    + assert (Hn' : ds_insert s4 = Z.of_nat n) by (subst s4; unfold il_nextA; dsred; lia).
      destruct (IH R1 m1 s4 (str + 1) Hn' HRI1 HK1 HX1 HL1 HIL1 HIV1 ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & B12 & Hfr2).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn'; lia).
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HK2|]. split; [exact HX2|]. split; [exact HL2|].
      split; [rewrite B12, EL4; reflexivity | FillWinF6aC.fw_chain].
Qed.

(* the loop test's pins: LREGSB's, a2 = lookahead (EVar 41) *)
Definition LPT : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (9, EAdd (EVar 32) (ELit 180)); (18, ELit 2147450880);
   (19, EAdd (EVar 32) (ELit 172)); (20, EAdd (EVar 32) (ELit 5932)); (23, EAdd (EVar 32) (ELit 80));
   (24, EAdd (EShr (EAdd (EVar 32) (ELit 96)) 3) (ELit 2147450880));
   (25, EVar 32); (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128));
   (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); (30, EAdd (EVar 32) (ELit 120));
   (31, EAdd (EVar 32) (ELit 112)); (12, EVar 41)].

(* the loop test's reads: the strm field's shadow (through its frame slot), strm, avail_in's shadow, avail_in *)
Definition LTR : list (option expr) :=
  [RVal (EAdd (EShr (EVar 32) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 42)].

Local Ltac sz_close :=
  lazymatch goal with
  | |- szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

Local Ltac run_lt s dirs :=
  let pins := eval vm_compute in LPT in
  let rdv := eval vm_compute in LTR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 32)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_lookahead s; cs_avail_in (ds_strm s)] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac lt_fin HL :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold FillWin6aA.LREGSA, FillWin6aA.LREGSC; repeat split; reg_goal HR Hfr | fr_weak Hfr]
  end.

(** the loop test: on to the next pass while lookahead < MIN_LOOKAHEAD and avail_in <> 0 *)
(*                   (proof only): one side goal of a run_lt run, by its shape: sz_close first on the szwrap goals;
   fails at once on the main continuation goal; else the old closer list *)
Local Ltac lt_close :=
  lazymatch goal with
  | |- context [mstepsF _ _ _ _] => fail
  | |- context [szwrap 32 _ mod 2 ^ 64] => first [sz_close | fwa_shape | fwaF_close]
  | _ => first [fwa_shape | fwaF_close | sz_close]
  end.

Lemma condA : forall regs m s,
  RI m s -> CSTL s -> LREGSB regs -> getr regs 12 = zw (ds_lookahead s) ->
  0 <= cs_avail_in (ds_strm s) < 2 ^ 32 -> 0 <= ds_lookahead s <= 65536 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m s6a_rom)
              (mkst R (if (ds_lookahead s <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s) =? 0)
                       then ((waddr! (AddrA.f_fill_window + 0x14c)) : word)
                       else ((waddr! (AddrA.f_fill_window + 0x920)) : word)) m s6a_rom)
    /\ LREGSA R /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aE ()) [] "#=NLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005NS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006`S1C!sL$f1O2g0084S1D!so+f4O3g009KS1E!te%9eS1Ff5g00:fS1GQ!uo$;IS1H!u`'1!uc+IO1S1JO1S1Kg00;gS1Lg00<CS1MQ15Q1KO2dO3!tE$<fS1Ng00=jS1Of!sf$!tH$?GS1Pg00?bS1Qg00@>S1Rg00@\S1Sg00B8S1Tf4!t>%U!sq$CPS1VQ1Ug00ClS1WQ!ti&!tc&X!s6$!w?$YO2S1ZO2O2Q1PQ1QQ1RQ1Of5O1O2!s5$!s2$Q!uQ,!s%;!x0$[O1S1\O1S1]!u5$!t<$^O1S1_O1S1`O1S1aO1S1bO2!tw$DIg00EPS1c!t171!s+1!s//!s%%!vw$d!t9'!t=%e!s,%f!s</!s9%g!t2:1Q!sT7h!t`=!s/%e!sZ3!s^%ig00FdS1j!zOB3HFWO<!w<'j!sJ$!w:$!s0$Q1WQ!wn&1!s%1!x2&kO1S1lO1S1mO1S1nO1S1oO2S1pO2S1q!v|$H:Q1cQ1gQ1hQ1iQ!taRRp,1SO2S1rQ!z6$I@S1sp,!z2$I]S1tO2Q1p!x7&Je!t9\VQ!{5$KkS1up,1p!z9+sQ!s7'g00M3S1vQ1Xg00MPS1w!sn$O1O2S1xO2S1y!tZ$S1z!t]$Nj!up`g00P1S1{!t]'S1|!t`'!s:&Q!tD%}!ux,Q7!tAcR>S1~!tA+20!tA'!s:&Q!uv'SDS21!uv,22O2S23!tX,Ta!tXcUjS24!tX,5!tX&!s:'g00W0S26!xo/X8!tCcY?S27!sI$!tD%8!y1$sQ!s;+g00ZDS29g00[VS2:g00\4S2;Q1T!v+'1S2<O2S2=O2S2>!tl,]MQ!yI+Q!v[+!s,$g00^d!u2WS2?O4!u7'HQ1]O1S2@Q!zY/2A!sC$!tH+1HQ1`O1S2BO2S2C!ti$_k!ti<Q!t023!sH/O2S2DQ1Q!s8,Q1bO2S2E!s}$aB!s}C!w=&bX!v^1F!se$d3!tdIRQ1S!sf1GO2Q1VQ2GQ1ZO2S2H!sv$eI!t]FsQ2FQ!sg$2=O2f@Q!#=-&B!#:=%EQ2:Q29Q!xj$fbS2IfC!#35$xO3!sH5h<S2J!sH'!w]+!sO6iTS2K!sO&!w#,!sO&g00jlS2LQ!z$$!sL$1Q2<!sn-g00l:S2MfCO1Q2M!t761w!sB$!tS0!tP%1!s[%!tC,O2!s$'g00mRS2NQ1>!s%$Pg00mlS2OQ1cp,3RNGg00o4S2Pp,2fxfGQ1GQ1<!#:V0!#;{1!#<G7!s+%7O1S2QO1S2R!x8%S!#:q%2T!#;-4!s?%UQ1LO3S2VfFg0105S2WO5Q!t^'0g011HS2XQ1=g011hS2Yg012FS2ZQ1OfEO1g012cS2[O2g014AS2\g014_S2]!yn%fE!w4$1RO2!x4%!uW81!uB4!s8'2SO1S2^!u69!u:%_!u:&`!t'4!vP/!t'-!v,=a!sq&bn010!s#$20000fFQ2WO5!|C$g015<S2c!#E5+0O3S2dQ16Q15O1S2e!y0$Xg016RS2f!vd$7YS2g!vB$8mS2hO3S2iQ1EQ1=Q1Ff2f!~k$jQ1FfIf1O2O3!#GF$i201rpB1120O2O2i211RpB0121O2f0!{j/Q2I!w1$!|X8Q2JfF!|SBQ2K!sJ&!|N4Q!|I+FO!|I4Q2MfF!|D>F!|D;F!|D;!u36G!u3FG!u3CG!u39G!u3>G!u3;G!u39Q!~J-Q!~E-!|`+KQ2VfJQ!|t1Q!|o$Q2YQ!|e%IO1Q2[O2Q2\Q!|V+IO!|V02`Q!zd4J!zd,Q2dQ2eQ!y{+!yr%M!yr/!ym,!yh;J!tC$!w>CJ!w>CJ!w>9J!w>>J!w>;J!w>:!te5K!teCK!te9K!te>K!te;K!te7!x{DOQ2VfN!x{BM!x{7M!x{EN!x{CQ!x{QK!tC$!vp@N!vp9N!vp>N!vp;N!vp8!t?2O!t?9O!t?>O!t?;O!t?5!x/DSQ2VfR!x/BQ!x/7Q!x/ER!x/CU!x/H!vJ'Q!vJ9R!vJ>R!vJ;R!vJ6!s{/S!s{>S!s{;S!s{3!wEDWQ2VfV!wEBU!wE7U!wEEV!wECY!|NKM!tR%!v-:V!v-;V!v-4!s]/W!s];W!s]1!vcD[Q2VfZ!vcBY!vc7Y!vcEZ!vcC]!vcJ1w!tR$!uh8Z!uh1g019M!#OfEp,3HD2p,3PV2p,3HAMO:!w%$r!s+$QQ!#Xz$!#\33!#F#44O1S2kO1S2lO1S2m!#Dz$nO!#E1/oO2S2!#[\0!sU%qO1S2rO2S2sO2S2t!tL'R!#Y3'O2S2u!s='yQ!sN%v!s7$|!s='}!s=&w!w1$0!s=&23!s=&x!s=$5!uP+!#U`'!uU4!u>$yO1S2z!u/%{O1S2|O2S2!t2'~!t+'>!s7%30!s~,1s!#bIE!s%YaO1!s$AS3!sA>2O1!thU1!s%@n!t<;!s$;S3!#a2$34O2!t[:!yn+8O1S35O1S36!sm57O2!#bM%S38!#bP'!wS%9O2S3:O2S3;O2O2S3<!s,%=!s,%>!s,%?!|u$,3HUBg01:fS3@!|<%!|7&O3Q!s82!#3PCaQ2Vf`!#3PA_!#3P6_O!#3PC`!#3PBc!#3PHg01<6S3A!~9+!w-$BO2S3CQ1RO3!#cU$!#dh$!s2%!|:+O2!#3{%3A!|N,!sb%D!sb&!sE'!#a%+XO2S3E!sE3{!sE0F!sE%28fhQ!#nw-m!#8z'!#P6$nQ1GQ15Q1X!#Q^$3GO2Q1NQ1s!sV$g01<VS3!yn84O1S3IO1S3J!yY%KO1S3L!s2%MO2O1S3N!t=;HQ2QO1S3O!tE&P!tE,!#5w/!#T`$kO1S3Q!zk,RO2S3SO1S3T!t/>RO1S3!#W5%3V!t/%3!u+$W!s\=11!th&XO1S3Y!sd&Z!tm=1Q!u{%[!tm,\O2S3]O1S3^!t7=3JO1S3!#Vh%3`!t/?!v#,mO1S3!#4d1S3b!w3%c!v&>lO1S3d!t;&e!t;3!x%%fO2S3gO1S3h!v>>2!#pq$3iO1S3j!sx&k!sx'g01=4S3l!u@43i!tz%!u8$nO2S3o!#o60!#4v%pO2S3qO2S3rQ34O2S3sO1S3t!t`>dO1S3u!tX&v!tX$!|{$1!u<A1Q1!x#$wO1S3xO1S3y!sj&z!wS9!z@%S3{O1S3|!w:%}!y`@!t&%~O1S40!t&%41!t&4[O1S42!su$43!su>3O1!sj&4!sj'Q3lQ3SQ!vN$45!vN%46O1S47!urAlO1S48O1S49!sz&:!uj9!sK%;O1S4<O1S4=O2S4>O1S4?!#4+$!t,5mO1S4@!s}&A!s}02|O2S4BO1S4C!#Z>-!s$/!#8cCpQ2Vfo!#8cAn!#8c6nO!#8cCo!#8cBr!#8cF!v3%pQ3GO2Q!#5[3qQ3PO2Q!#4j3qQ3VO2Q!#4L3qQ3ZO2Q!#3S3qQ3`O2Q!~V4qQ!~@$!}|4qQ!}^$!|Z4qQ!|D?qQ!{v$!{P4qQ!{2$!zq4qQ!z^$!z@4qQ!yz$!yN1qQ!y8$!x|>!si/r!vW:r!vW:r!vW:r!vW:r!vW:r!vW:r!vW@r!vW:r!vW:r!vW:r!vW7r!vWA!|SDtQ2Vfs!|SBr!|S7r!|SEs!|SCv!|SMt!xb:u!xb:u!xb:u!xb:u!xb:u!xb:u!xb@u!xb:u!xb:u!xb:u!xb7u!xbB!sg/v!v=:v!v=:v!v=:v!v=:v!v=:v!v=@v!v=:v!v=:v!v=:v!v=7v!v=?!{wDxQ2Vfw!{wBv!{w7v!{wEw!{wCz!{wMx!xH:y!xH:y!xH:y!xH:y!xH:y!xH@y!xH:y!xH:y!xH:y!xH7y!xH@!se/z!u{:z!u{:z!u{:z!u{:z!u{@z!u{:z!u{:z!u{:z!u{7z!u{=!{CD|Q2Vf{!{CBz!{C7z!{CE{!{CC~!{CM|!x-:}!x-:}!x-:}!x-:}!x-@}!x-:}!x-:}!x-:}!x-7}!x->!sc/~!ua:~!ua:~!ua:~!ua@~!ua:~!ua:~!ua:~!ua7~!ua;!zgCp+01AQ2Vp+01@!zmB~!zm7~!zmD!t%,!zp=p+01C!zsL!u'%!w{8p+01B!w~9!sA&!x%7!sA&!x+=!sG&!x/7!sA%!x28!sA&!x57!sA&!x84!s>&!x;:!sg2C!u_=C!u_=C!u_CC!u_=C!u_=C!u_=C!u_:C!u_9!zrGE!zr&D!zrA!t4$!zu6!s>&!zxFD!zxFG!zxPE!w|=F!w|=F!w|CF!w|=F!w|=F!w|=F!w|:F!w|:!se2G!uB=G!uBCG!uB=G!uB=G!uB=G!uB:G!uB7!z>GI!z>&H!z>EG!z>:G!z>HH!z>FK!z>PI!w_=J!w_CJ!w_=J!w_=J!w_=J!w_:J!w_8!sc2K!t}CK!t}=K!t}=K!t}=K!t}:K!t}5!y\GM!y\&L!y\EK!y\:K!y\HL!y\FO!y\PM!wBCN!wB=N!wB=N!wB=N!wB:N!wB6!sa2O!tZ=O!tZ=O!tZ=O!tZ:O!tZ3!xtGQ!xt&P!xtEO!xt:O!xtHP!xtFS!xtPQ!vw=R!vw=R!vw=R!vw:R!vw4!s_2S!t==S!t==S!t=:S!t=1!x4GU!x4&T!x4ES!x4:S!x4HT!x4FW!x4PU!vZ=V!vZ=V!vZ:V!vZ2!s]2W!sx=W!sx:W!sx/!wRGY!wR&X!wREW!wR:W!wRHX!wRF[!wRPY!v==Z!v=:Z!v=0!s[2[!s[:[!s[,!vpG]!vp&\!vpE[!vp:[!vpH\!vpF_!vpP]!ux:^!ux,!tG%!$t+T!sm$!t2$O;!$Um$=QS4D!$bf-!t~$p!$0R-!s[$O9!sV%>VS4E!t;&!t,/+01_!u{$g01?jS4F!tc-2ds!sF0A=S4G!s8$g01BAS4H!$2i$1jO2S4IQ1j!yb%!sK&p,1SQ1t!s:0!$9]'!$V8'!s?+{!s?;!$/D&22!s?1!$/|'26!s?$g01B^S4Jg01Ce!vz3dsO4S4K!w?&!uL$!{^%=g01E7S4L!wz$A!sG%f0O1g01EPS4MQ1@O1S4NO3O1S4OQ!sP++01af1O1Q!sB%!y<%i221x!yA$2!x%,_O1O2!s$5!{vGb!{v&a!{vE`!{v:`!{vHa!{vFd!{vD!zR5a!zR4`!zR$Q!zM;b!tR%!zH7!sA'!xo$bQ!z14b!z16b!z1;b!z1;b!z1;b!z14Q4JQ!yk/b!yk'Q!y?2d!y?4!y:3b!y::!vH>c!vH=c!vH/c!vH5c!vH6c!vH;c!vH;c!vH;c!vHDc!vH;e!vHDc!vH7!|ZGf!|Z&e!|ZEd!|Z:d!|ZHe!|ZFh!|ZE!xe:e!xe=f!xe/f!xe5f!xe6f!xe;f!xe;f!xe;f!xeDf!xe;h!xeDf!xe8!v#:g!v#/g!v#5g!v#6g!v#;g!v#;g!v#;g!v#Dg!v#;i!v#Dg!v#5!{dGj!{d&i!{dEh!{d:h!{dHi!{dFl!{dE!xD6i!xD/j!xD5j!xD6j!xD;j!xD;j!xD;j!xDDj!xD;l!xDDj!xD6!tH+k!ub5k!ub6k!ub;k!ub;k!ub;k!ubDk!ub;m!ubDk!ub3!z~Gn!z~&m!z~El!z~:l!z~Hm!z~E20!z~E!ve$m!x#5n!x#6n!x#;n!x#;n!x#;n!x#Dn!x#:!uK$!x#An!x#4!tF+o!uM6o!uM;o!uM;o!uM;o!uMDo!uM;1!uMDo!uM1!zLF22!zL%21!zLD20!zL920!zLG!t/&!zLA4!zLI21!wj522!wj:22!wj:22!wj:22!wjC!sU'!wj54!wjC22!wj2!tD+3!u7;3!u7;3!u7;3!u7D3!u7;5!u7D3!u7/!yyG6!yy&5!yyE4!yy:4!yyH5!yyF8!yyJ5!wT;6!wT;6!wT;6!wTD6!wT;8!wTD6!wT0!tB+7!tt;7!tt;7!ttD7!tt;9!ttD7!tt,!yHG:!yH&9!yHE8!yH:8!yHH9!yHF<!yHJ9!w9;:!w9;:!w9D:!w9;<!w9D:!w9-!t@+;!tY;;!tYD;!tY;=!tYD;!tY'!xjG>!xj&=!xjE<!xj:<!xjH=!xjF@!xjJ=!vv;>!vvD>!vv;@!vvD>!vv+!t>+?!t>D?!t>;A!t>D?!t>%!x4GB!x4&A!x4E@!x4:@!x4HA!x4FD!x4JA!v[DB!v[;D!v[DB!v[&1Pg01F2S4P!#Oz$+02Cg01GG!#P5%dsO2S4QO3Q!sH2H_S4!$pq$1!#nAG2F!wJ&E!wJED!wJ:D!wJHE!wJFH!wJBI!ue/EQ!uw3FQ!ur-!va$J7S4SQ1cp+02G!$r'&Q!$q~$!%F9%2S4Tg01K9S4UQ!s%7g01KXS4VO1O1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]Q3SO5!y&$!tE;!s%+!%J%$O1S4!tW+_Q4]!$ob635!sQ'`!sO%a!t3B!sN$!sP$b!sy1!t:$2S4c!ttH!${g,2S4d!tl8!$qJ'!$}J02S4e!v$I1Q19!uU'f!sb'g!u,2f!s=%h!sy@\!sK%i!tv:3X!t5'j!sO%k!toIm!uK/l!t'43{O1S4m!sE%n!w_C<!so'oQ4]!zk$!vCJ2yO1S4p!tZ/qQ4]Q3g!shB2{!sV'r!sV$s!xiI~!t8/s!ul%!%2D+!sR'!$w>$:O1S4t!vz%u!sX%v!t4Ix!s[%w!t7'x!t7$!%3R'!v:Hd!tx/y!tx&!$vy/!t-$2S4z!$s%%{!$s%%|!t/B3m!s}'}Q4]Q4z!sVCa!sV'~!tU,3g!tD%50!tD%5!uM@!y_&52!t?$6!vdI[!ux-53!s`$B!s`?3L!sQ%4!sQ$>!t^@jO1S55O2S56!uJ+!vv$!uK%7!uK&8!sk@^O1S59O2S5:!zB$oO5g01L7S5;O2!s$G!#:iFJ!#:i%I!#:iDH!#:i9HO!#:iFI!#:iEL!#:iA1!vI,IQ4TQ!#916JQ!#8`$!#8=3JQ!#7~$!#7m3JQ!#7L$!#6z3JQ!#6Q$!#6@3JQ!#6-$!#5c3JQ!#5B$!#5%3JQ!#4j:JQ!#4A9JQ!#4&9JQ!#3a$!#353JQ!~iAJQ!~H%!}y4JQ!}b:JQ!}K%!}54JQ!|{:JQ!|Z:JQ!|H:JQ!|3%!{t4JQ!{_,Q!{ZL!sh/K!xz;K!xz;K!xz;K!xz;K!xz;K!xz;K!xz<K!xz;K!xz;K!xz;K!xzBK!xz;K!xz;K!xz;K!xz;K!xz;K!xz;K!xz;K!xzU!#5TFN!#5T%M!#5TDL!#5T9L!#5TGM!#5TEP!#McD!v,'M!{?;N!{?;N!{?;N!{?;N!{?;N!{?;N!{?<N!{?;N!{?;N!{?;N!{?BN!{?;N!{?;N!{?;N!{?;N!{?;N!{?;N!{?;N!{?V!sf/O!x_;O!x_;O!x_;O!x_;O!x_;O!x_<O!x_;O!x_;O!x_;O!x_BO!x_;O!x_;O!x_;O!x_;O!x_;O!x_;O!x_;O!x_S!#4vFR!#4v%Q!#4vDP!#4v9P!#4vGQ!#4vET!#4vLQ!z|;R!z|;R!z|;R!z|;R!z|;R!z|<R!z|;R!z|;R!z|;R!z|BR!z|;R!z|;R!z|;R!z|;R!z|;R!z|;R!z|;R!z|T!sd/S!xD;S!xD;S!xD;S!xD;S!xD<S!xD;S!xD;S!xD;S!xDBS!xD;S!xD;S!xD;S!xD;S!xD;S!xD;S!xD;S!xDQ!#4@FV!#4@%U!#4@DT!#4@9T!#4@GU!#4@EX!#4@LU!za;V!za;V!za;V!za;V!za<V!za;V!za;V!za;V!zaBV!za;V!za;V!za;V!za;V!za;V!za;V!za;V!zaR!sb/W!x%;W!x%;W!x%;W!x%<W!x%;W!x%;W!x%;W!x%BW!x%;W!x%;W!x%;W!x%;W!x%;W!x%;W!x%;W!x%O!#3bFZ!#3b%Y!#3bDX!#3b9X!#3bGY!#3bE\!#3bLY!zF;Z!zF;Z!zF;Z!zF<Z!zF;Z!zF;Z!zF;Z!zFBZ!zF;Z!zF;Z!zF;Z!zF;Z!zF;Z!zF;Z!zF;Z!zFP!s`/[!wf;[!wf;[!wf<[!wf;[!wf;[!wf;[!wfB[!wf;[!wf;[!wf;[!wf;[!wf;[!wf;[!wf;[!wfM!#3+F^!#3+%]!#3+D\!#3+9\!#3+G]!#3+E`!#3+L]!z';^!z';^!z'<^!z';^!z';^!z';^!z'B^!z';^!z';^!z';^!z';^!z';^!z';^!z';^!z'N!s^/_!wK;_!wK<_!wK;_!wK;_!wK;_!wKB_!wK;_!wK;_!wK;_!wK;_!wK;_!wK;_!wK;_!wKK!~NG!$o-%2!$o-D2!$o-92!$o-G2!$o-E2d!~NMa!yh;b!yh<b!yh;b!yh;b!yh;b!yhBb!yh;b!yh;b!yh;b!yh;b!yh;b!yh;b!yh;b!yhL!s\/c!w0<c!w0;c!w0;c!w0;c!w0Bc!w0;c!w0;c!w0;c!w0;c!w0;c!w0;c!w0;c!w0I!}pG!$pD%2!$pDD2!$pD92!$pDG2!$pDE2h!}pMe!yM<f!yM;f!yM;f!yM;f!yMBf!yM;f!yM;f!yM;f!yM;f!yM;f!yM;f!yM;f!yMJ!sZ/g!vl;g!vl;g!vl;g!vlBg!vl;g!vl;g!vl;g!vl;g!vl;g!vl;g!vl;g!vlG!}9G!$qq%2!$qqD2!$qq92!$qqG2!$qqE2l!}9Mi!y1;j!y1;j!y1;j!y1Bj!y1;j!y1;j!y1;j!y1;j!y1;j!y1;j!y1;j!y1H!sX/k!vQ;k!vQ;k!vQBk!vQ;k!vQ;k!vQ;k!vQ;k!vQ;k!vQ;k!vQ;k!vQE!|ZG!$sM%2!$sMD2!$sM92!$sMG2!$sME30!|ZMm!xn;n!xn;n!xnBn!xn;n!xn;n!xn;n!xn;n!xn;n!xn;n!xn;n!xnF!sV/o!v6;o!v6Bo!v6;o!v6;o!v6;o!v6;o!v6;o!v6;o!v6;o!v6C!{|F3!$t}%3!$t}D3!$t}93!$t}G3!$t}E34!{|L31!xS:32!xSA32!xS:32!xS:32!xS:32!xS:32!xS:32!xS:32!xS:32!xSD!sT/3!usB3!us;3!us;3!us;3!us;3!us;3!us;3!us;3!usA!{FG!$vJ%3!$vJD3!$vJ93!$vJG3!$vJE38!{FM5!x8B6!x8;6!x8;6!x8;6!x8;6!x8;6!x8;6!x8;6!x8B!sR/7!uQ;7!uQ;7!uQ;7!uQ;7!uQ;7!uQ;7!uQ;7!uQ?!zaG!$wc%3!$wcD3!$wc93!$wcG3!$wcE3<!zaM9!wn;:!wn;:!wn;:!wn;:!wn;:!wn;:!wn;:!wn@!sP/;!u6;;!u6;;!u6;;!u6;;!u6;;!u6;;!u6=!y|G!$xu%3!$xuD3!$xu93!$xuG3!$xuE3@!y|M=!wS;>!wS;>!wS;>!wS;>!wS;>!wS;>!wS>!sN/?!ts;?!ts;?!ts;?!ts;?!ts;?!ts;!yFG!$z/%3!$z/D3!$z/93!$z/G3!$z/E3D!yFMA!w8;B!w8;B!w8;B!w8;B!w8;B!w8<!sL/C!tX;C!tX;C!tX;C!tX;C!tX9!xhG!${M%3!${MD3!${M93!${MG3!${ME3H!xhME!vu;F!vu;F!vu;F!vu;F!vu:!sJ/G!t=;G!t=;G!t=;G!t=7!x2G!$ln%3!$lnD3!$ln93!$lnG3!$lnE3L!x2MI!vZ;!$h6:3!$h6:3!$h67!sH0!$c6:3!$c6:3!$c65!wTG!$bn%3!$bnD3!$bn93!$bnG3!$bnE3!$bnL3M!v?;!$^6:3!$^65!sF0!$Y6:3!$Y63!vvG!$Xn%3!$XnD3!$Xn93!$XnG3!$XnE3!$XnL3Q!u|;!$T63!sD0!$O61!v@G!$Nn%3!$NnD3!$Nn93!$NnG3!$NnE3!$NnL3U!ua2!u}/W!$|=-2{O1O2S5<Q4!%#K']!$|~%=!$|~%>!vML!$EY%3!$EYD3!$EY93!$EYG3!$EYE3!$EYAp+01A!v4,YQ!uz%!ud&g01LS!%<6%!%~lL!'9%%4HSHW!'8|$p,6HLFimgp+03[!vB$!t<$O@g01Mip!%wJ/!s}&sp!sS$O6!%9/$O<S5?!uG$O1!s8%PSS5@!s80QoS5A!u@&\p!%Vk%!v<$!s=,!%P//!sB4{!sB>!%DY,!sB3!%?g-!wT%:Q2:Q1Q!'fN+f!yw$B!'8I$!'Wl$Q2>O2S5C!'0I$f2O2S5Dg01S<S5E!t&&af4f3O4!x,+!s++i234len'!xA$3i242P!s2%4!v&%THS5F!v&,2!&%_$!sC&UXS5G!v,5!'2/%Q2=O2S5HQ!sJ%]!u;,Q2=!ya'O2!s$3!|%G_!|%&^!|%E]!|%:]!|%H^!|%Fa!#3PC!z0%^!yv$Q!z'%_!s3&!xk'_!y~9_!y~>_!y~>_!y~>_!y~;5BQ5CQ5DQ!yM+d!yM;!yE%!y?+Q!y:+_!y:0!xi&!&/W2!y&+`!y&K!vV+`!vV2`!vV9`!vV>`!vV>`!vV>`!vVMe!vVT`!vV7`!vV;a!vVH!|XGc!|X&b!|XEa!|X:a!|XHb!|XFe!|XE!xs$b!xs2c!xs9c!xs>c!xs>c!xs>c!xsMh!xsTc!xs7c!xs;d!xsI!u4/d!vG9d!vG>d!vG>d!vG>d!vGMi!vGTd!vG7d!vG;e!vGF!|:Gg!|:&f!|:Ee!|::e!|:Hf!|:Fi!|:E!wQ'f!xd9g!xd>g!xd>g!xd>g!xdMl!xdTg!xd7g!xd;h!xdG!u2/h!v->h!v->h!v->h!v-Mm!v-Th!v-7h!v-;i!v-D!{jGk!{j&j!{jEi!{j:i!{jHj!{jFm!{jMj!xK>k!xK>k!xK>k!xKL40!xKTk!xK7k!xK;l!xKE!u0/l!uh>l!uh>l!uhM1!uhTl!uh7l!uh;m!uhB!{3Go!{3&n!{3Em!{3:m!{3Hn!{3E41!{3Mn!x,>o!x,>o!x,M4!x,To!x,7o!x,:40!x,C!u--40!uJ=40!uJM5!uJS40!uJ640!uJ;1!uJ@!zOF43!zO%42!zOD41!zO941!zOG!t/&!zOA5!zOL42!wg>3!wgM8!wgT3!wg73!wg;4!wgA!u+/4!u+M9!u+T4!u+74!u+;5!u+>!ykG7!yk&6!ykE5!yk:5!ykH6!ykF9!ykM6!wIM<!wIT7!wI77!wI;8!wI>!#by$g01Vl!#b_9O5!#^m$X@S5I!#HZ&2S5J!tH$I!tC02S5K!s='{!s=0L!s='!|x-2S5M!s=&!vJ/2S5N!s='!u-/!{I$1Q!'be$YQQ1j!'o;'Q39O!sv$OO2S5PO2S5QO2S5RO2S5S!y}G<!y}&;!y}E:!y}::!y}H;!y}F>!y}EJQ5S!vC$KQ5R!uWG@!uW&?!uWE>!uW:>!uWH?!uWFB!uWE!uN$1PQ5LQ5Q!uWGD!uW&C!uWEB!uW:B!uWHC!uWFF!uWE!uN$1PQ5MQ5P!uWGH!uW&G!uWEF!uW:F!uWHG!uWFJ!uWE!uN$1PQ5NQ5O!uWGL!uW&K!uWEJ!uW:J!uWHK!uWFN!uWENQ5Og01Zd!&jN14M!#6I'+04Lg01[lS5Tg01\GS5U!sTAO8!#6m$]RS5V!#8=%M!sD,4!sD%^]S5W!sD<_fS5X!sD<`oS5Y!sD'!#6x'!#8D%!vh+LO1O6g01b:S5Z!sr,2zp!sG-4!#?d&p+02\O3O9!#vD'4M!%{0'RO2S5[Q4]!t;+O5g01cCQ2:Q5[Q2:!s\,Of0!sO1i251z!w<$5f0p,1Sg01c_S5\p,1SO1O6!sb,N!t=$!sd0p!%/l$!&o824O!#;30+04N!&o8$!we5P!we/O!we$Q!w`+P!s?,!#<x$W!s?;X!s?;!wQ'P!wQ<O!u]$!wL+P!wL/O!wL/!|sGS!|s&R!|sEQ!|s:Q!|sHR!|sF!+?8D!wV5R!wV/Q!wV2!s?+R!wV2!s?4X!s?;!wV'S!wV<R!wV1S!wV/R!wV0!ti/T!t7'S!ti2!s?4X!s?;!ti'T!ti<S!ti1T!ti/S!ti,!y?GW!y?&V!y?EU!y?:U!y?HV!y?F!+A2D!w-+V!vT'U!w-2W!s?'V!w-2!s?4!w-'W!w-<V!w-1W!w-/V!w--!tN/X!t5'W!tN2!s?4!tN'X!tN<W!tN1X!tN/W!tN'!xTG[!xT&Z!xTEY!xT:Y!xTHZ!xTF!+B{D!vk+Z!vR'Y!vk2[!s?'Z!vk2[!vk<Z!vk1[!vk/Z!vk+!t3/\!t3'[!t32\!t3<[!t31\!t3/[!t3%!wvG!$+j%4!$+jD4!$+j94!$+jG4!$+jE4!$+jE!vP'^!vP']!vP2_!vP<^!vP1_!vP/^!vP&!sp/`!sp<_!sp1`!sp/_O1O4!w@G!$#R%4!$#RD4!$#R94!$#RG4!$#RE4!$#RE!v5'b!v5<a!v51c!v5/bO1O4g01d@!sD&d!sm<cO1f1O7!#Bf+d!+If/3BO2S5]Q4YQ!sY/!#D3%eLS5^g01fWQ37p!$;e8O6S5_Q4VQ4UQ4VO1g01gcS5`!#YG%1RQ1RO4S5ag01hC!+w?/37!$<gA!+w?%5bg01iMS5cg01j8S5d!t>-O!+Bv&!+6f%O2S5eg01jPS5fg01k5S5gQ2:Q5dg01kTS5hQ1Vg01l4S5iQ4!,$=$1lVS5j!u#%O2S5k!t,'!+7e'!sD&!t3,lO<g01m0S5mg01mPS5n!ut$n<S5oQ!s3'\S5pQ2:!s3$o:S5q!s3+XS5rg020<S5s!s;&20gS5tg021FS5uQ5ug021fS5vg022FS5wQ2:g0231S5x!tz,yg023TS5zQ!s<&!tr,{O4g024;S5|O7g024[Q!t;&Q5vO2S5}g025=S5~f0f2!uZ$Xg025oS60O2S61Q1!+n{$26Of0f2O2Q60O3dg027;!tP%f1O3S62O4S63i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q5ef0i297__arith!s<$9O4Q5cQ5d!wH+4\!xR&!+<7&H!+QN$64O2S65Q5fQ!xP'Q!xK$Q5i!x,5lQ4\Q64!x6&!sb%6O<Q5m!wr$Q!wz&Q!wu&Q!wp&Q5r!vQ,tQ!w\$Q5vQ!wR$Q5{Q!w=+!sy%7O4Q5|O7Q5}Q63!v#%!us%!uj&65f0!u_,!u\+g027ZS68g028:S6!+e<$:O2S6:Q5_O2S6;O2e!x3$8ZS6<g029aS6=Q6:Q4VQ5_Q5aO4S6>Q!s:&!uv&!s?+?O2Q5^Q!}b&ZQ5aQ5b!w0'VQ4Z!|W04O1S6@O2S6A!v~:!sQ$5kQ4ZQ6@!vt'!sX$B!vtdy!vt-!sy$C!vtDA!vt/!uK%Z!yP+6@!wd&D!uC:!u:$6B!y9&!y-e6CQ5zQ!x{FD!x{2ZQ!xV$S6EO7Q6<Q!x>,Z!x9,F!x9,!|1'!x>2!s=+!|H1!vk%G!|@M!v6&!|5i!x4FG!v,-!uy+?Q6FO2g02:=S6Hg02;QS6IQ1QQ2p!#VL+2!s7$}p,1SO2O2S6Jf0!s\$;kS6KQ6JO1Q6HQ!s_%1sQ!'M2&37O2S6L!s-&M!sw4Q6L!sv%N!#5U$KQ6N!sq/6M!tA%!t^&!sT'Of4!sT&O!sT,!+_[$!s|$3!#F6'!,2'%2!s%O1!s%R!,%h=!s$IS6P!v8/2~!u\%QfO!u\&Q!u\00!+bM%!u\06P!#mw'O2Q2x!si%RfT!si&R!si/!,<P%}!si5{!si,w!si%SfY!si&S!tT0u!si$y!si5u!si,v!si%Tf^!si&T!tT0r!xE&!si2!xa&2t!sd%Ufc!sd&UO1g02=A!#EB%o!|^%4uO1S6V!zM$=cS6W!}K$!sH+6V!yU%6!s;-O2!#F0+!sJ'O3!s:+50!s^'2XQ!sv-51!sv651!sv%!#GmC5!%1|%5!%0s$S6X!#Gp5f!#G`25!%1o+S6YO1S6Z!#Gf;5!%1uE5!%1u7S6[!#Gi,1!uh,2!uh&g02>G!tc,!+W:$6\!tf$g02>iS6]Q!+_Z$!s<%3Q2]!s1&!~8$Y!vj$!sJ'!so+!#z?'!&oBF5!%,{%5!%+r$S6^!v`5\f2O1!v>;!%,RE5!%,R7S6_!v>1!u<16!u<+S6`g02?L!u2%!#HPEp,2HFO9S6aQ1Pg02@fS6b!up&1bQ4H!#4nN!,790!$<_$!s$ES6cQ1bO2O3S6dQ1PQ!tO'g02AhS6eQ1bO1S6fQ4HQ6eQ6cO1Q6f!sW%g!sW/Q!#89$3S6h!s=/p,1SQ2oO3S6i!sU0!#}L/S6j!sC1!'&6-S6k!sC1!&|g-S6l!sC0!#N?'2|O3S6mQ1PQ5H!sF-!#~R5S6n!wG%C:S6o!u-4p!t/$o!u-9q!sC1!u-1r!sC1!u-1s!sC0!u-2t!u-'o!u-@u!ur058!#<n$Q3lQ4HQ2p!#Kx,6v!$hb$6wQ57O2!s@/!ty$y!w%1!&k:$!ua'!s`%zQ!+p_$!t1-1y!so/{!sO&|Q6z!t1/O3S6}!t-7{!t-0~!t-6}!t--70!sO%71Q6~!t-272!t-7~!t-/73!t-523!t-/4!sO&5Q73!t-36!t'3!#U@+!sZ$!&jY%7!wI2!u609!sR&:Q7!wI17;O3S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7O!v@$dQ7N!#6mF!$+H%5!$'?$S7P!#6m-b!s@,!#6O@!$'Y7S7Q!#6O+S7Rf0!te&1PQ6gQ7M!tnG!$'_%5!$&V$S7S!tn4!$&pE5!$&p7S7T!tn/Uf0!te&1PQ6hQ7L!tnG!$&v%5!$%m$S7V!tn4!$&/E5!$&/7S7W!tn/Xf0!te&1PQ6iQ7K!tnG!$&5%5!$%+$S7Y!tn4!$%FE5!$%F7S7Z!tn/[f0!te&1PQ6jQ7J!tnG!$%L%5!$$C$S7\!tn4!$$]E5!$$]7S7]!tn/^f0!te&1PQ6kQ7I!tnGP!tn&O!tn&_!tn4O!tnFR!tn9`!tn/af0!te&1PQ6lQ7H!tnGT!tn&S!tn&b!tn4S!tnFV!tn9c!tn/df0!te&1PQ6mQ7G!tnGX!tn&W!tn&e!tn4W!tnFZ!tn9f!tn/gf0!te&1PQ6nQ7F!tnG\!tn&[!tn&h!tn4[!tnF^!tn9i!tn/jf0!te&1PQ6pQ7E!tnG`!tn&_!tn&k!tn4_!tnFb!tn9l!tn/mf0!te&1PQ6qQ7D!tnGd!tn&c!tn&n!tn4c!tnFf!tn9o!tn/pf0!te&1PQ6rQ7C!tnGh!tn&g!tn&q!tn4g!tnFj!tn9r!tn/sf0!te&1PQ6sQ7B!tnGl!tn&k!tn&t!tn4k!tnFn!tn9u!tn/vf0!te&1PQ6tQ7A!tnF60!tn&!+xj$S7w!tn4o!tnE62!tn9x!tn/yf0!te&1PQ6uQ7@!tnG4!tn%63!tn&z!tn3!s@&!tnA6!tn9{!tn/|f0!te&1PQ6yQ7?!tnG8!tn&7!tn&}!tn47!tnF:!tn9~!tn-80f0!te&1PQ6}Q7>!tnG!#D-%6!#D-%81!tn4!#D-E6!#D-88!#wZ,S83f0!te&1PQ72Q7=!tnG!#D-%6!#D-%84!tn4!#D-E6!#D-885!tn/6f0!te&1PQ76Q7<!tnG!#D-%6!#D-%87!tn4!#D-E6!#D-888!tn,f0!tb%g02DUS89g02E6S8:g02F>S8;Q1cp+06Eg02GDS8<!s|$g02HHS8=!#uL$HeS8>Q2:p,1SQ!s0&2sp!s1%!#Ok+!s5&{!s51~!s50!#M''!s5&!#Qk'!sT&!%g2&!sF'1!s611O!vY$!s6,!#Y[%6DO1O1S8?Q5mQ2:O1O3!s$7g02IES8@!s0$JLS8AQ2I!sx'2K!s0+J!s0+;!t-/O4g02KQS8BO4S8CO3S8Dg02LUS8EQ2hg02M]S8Fg02NOS8GQ1!,6b$2Q!'@|$O1S8HO1S8Ig02OWS8J!'J`7!s%s]O1S8KO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8!t,$^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO4S8mQ8>Q!z]$P_S8nQ8JQ!sl%oQ55Q4]g02QgS8pg02RoS8q!sG$!t:$rQ3pO2S8sQ8G!,?Y$8tO2S8uO4S8v!s}%Q8nQ8sQ34!v9$VO1Q8GQ1RO1O4S8w!sJ'!x<&T7S8x!sG'!sO/y!ss-rQ1RQ4]!tU$!uP$zO4S8{!sH-qQ8pQ8z!td$BO1O2!tv&|!tU:}!sb'!t5/zQ3BQ4YQ!yK%!vN%~O1S90O4S91!u0/Q8xg02Ti!z>$;O1S92g02V1Q1YQ90O2S93O2S94!tB-95Q5mQ8!|G$S96O3S97O3S98O3S99O3S9:O3S9;O3S9<O3S9=g02W9S9>!%Eb'9?Q!,RL$3]!#iz$1R!s?&@!s4&5=O2!#4W'000S9Ag02WjS9BQ1X!v3%9!%?W%!,Gw$9D!so'pO!#{j&!sz%E!so1F!sN&!s\%GQ5;g02XRS9H!t$%f1O3pB0000i2:2HapB012:S9IQ!sS$Q9@!#6@,:S9Jg02Y6S9Kp,1S!$0y$9L!#nR%1R!s7&M!s4'CO2S9N!t`1OQ!uL%1oO2S9PQ!uA+1o!uA+1p!v/3Q!t^'!u-$1o!u-,!u$'R!sH&!ss&!sh/!sF$S!tF&2rO2S9T!tF,2r!tF+2s!tF3U!tF02r!tF5V!tF0!sh0!sF$WQ9>!vK%!wf$XQ1rQ!xh,7!t?3Y!v='YO2S9Z!v=-Y!v=,Z!s\3[!v=1Y!tu5\!v=1Z!tu3]Q9>!'Mz'9^!x0'gO2!t|-0!tF3_!s\$o!s\&`!s\'o!s\/3r!s\3aQ9>Q!'PT&9b!sN&4z!s\/4{!s\3cQ9K!#;|+!{7%dQ20Q9G!t8'EO2S9e!s]1f!tq$!wE'g!sQ'S!t;05!t;3h!t;${!t;0iQ1|!t;-FO2S9j!s]1kQ9K!$:$19lQ25Q!{z,DO2S9m!s]1nQ2:!$$]2g02YgS9oQ2:f1O2S9p!$$g&g02ZES9q!$$l8!$%'=g02ZiS9rQ2:Q13O2S9s!$-T,VO2S9t!$%F&4MQ5u!$%{B9sg02[LS9u!sk&8HO2S9v!sk&O8!$&5:i2;4__x1!z\$!$6t$Vf0!#xt&f1!so$!z_-;f0!#@q%WO1p+01UO2!$&t$i2<7__sat3!s7%<i2=!s7&!tF%=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&!ts%@i2A!s7&!t~%Ai2B!s7&8!s7$Bi2C!s7&9!s7$Ci2D!s7%4!$+]$Di2E!s7&1!s7$Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7&!tx%MQ1Qg02\3S9wQ8CQ8lO2Q!s1&IO2O2eQ!#Fz+!s<$mO4eS9xQ89Q8:Q8DQ8vQ9<g02]7S9y!sQ+!%]n&Q58p+02dg02^ES9z!{B$8!xR$E!s2%f0O3!xh$5S9{!$6f%58O2S9|Q3AQ58!,T9&vQ3BQ5h!#C1$9}O2S9~O2S:0O2S:1g02^cS:2Q58Q:0g02_FS:3!#6j+:4!'mM%2:Q3q!#y_$:5O1S:6!s<%!$E&$s!t6$q!#r;$!,^v%!sf%7!#J`+S:8g02_gS:9!sG-:Q9EQ!$/V%RQ:7!#7H$:7!sE$!{#'S:;g02`NS:<!sa-=Q1V!td&2S:>!sl$!s7$!sl%QQ:7!#~D%!sl'?g02a5S:@!sl-AQ:5!vu'!sV$!t}+Bg02a[S:C!sT-D!sT,:7p,1S!sU,EQ57!s>%!s+$3!#@L':FQ!vM'Q3]!vL-=!vL$!sN,G!vK/HQ:9!sA,I!vE1!-<,%:G!vE2JQ:<!s[,KQ!v40G!v4&G!v42LQ:@!s[,M!v--=!v-0NQ:C!sN,O!v$-GQ3]!sN,PQ5=!s=&!v#&!v\'Q!v#-!yM-45!v#&!sN'R!v#/S!v#$!sA'T!v#1R!v#&R!v#2U!v#$!s['V!v#1R!v#&R!v#2W!v#$!s['X!uW,45!v#0Y!v#$!sN'Z!v#-RQ3!y$-[Q45!s=&!v#&!#>[%:\!v#-g!y$-0!v#&!sN']!v#/^!v#$!sA'_!v#1]!v#&]!v#2`!v#$!s['a!v#1!#Gt%:]!v#2b!v#$!s['c!y$-0!v#0d!v#$!sN'e!v#-]Q3g!sN,fQ50!s=&!v#%!#@H&:g!v#,4z!y$-{!v#%!sN+h!v#/iQ:9!sA,j!v#1h!v#&h!v#2kQ:<!s[,l!v#1h!v#&h!v#2mQ:@!s[,n!y$-{!v#0oQ:C!sN,p!v#-hQ4z!sN,qQ4{!s=&!y$&!#D#%:r!y$-o!v#,3r!y$&!sN's!v#/t!y$$!sA'u!v#1s!v#&s!v#2v!y$$!s['w!v#1s!v#&s!v#2x!y$$!s['y!uW,3r!v#0z!y$$!sN'{!v#-sQ3o!sN,|Q3r!s=&!v#%!#DW0:}!#9n+1X!#9n%~O1S;!,~''!sV+!vI$1X!$'Z/!sk$;1O2Q3F!vO-;2Q:9!sL33Q9DQ1PQ9j!u{$F!s=$!up+;4Q:<!sY35Q1V!tf&2S;6!v^&1X!t<$Q1Q!sl$!v^/;7Q:@!sl38Q:~!uD&;1!vd/;9Q:C!sT3:!sT,3F!$@~+!sZ+;Q;1!sC&!vp&!#I^/;<Q!vZ,~!vZ7!sU1=O2Q3E!vZ/>!vZ$!sL1?!vZ'e!vZ$E!vZ2@!vZ$!sY1AQ!vO0E!vO&E!vO2B!vO$!sa1C!vO-!#:9/;D!vO$!sT1E!vO-E!$E:+!sZ+FQ;=!sC&!vO%!#K;0;G!#A1,B!zA%;HO1S;I!s<&!sV+!}d&B!$0h0!sk$JO2Q3D!ve/KQ:9!sL3LQ!#V~%!s4$M!vp$m!vp$D!s:$!v5,NQ:<!sd3O!sP$B!zL&P!~+'B!tG$!v{$D!v{2QQ:@!sl3RQ;H!v{'J!v{0SQ:C!sT3T!sT,3D!$Iz+!sZ+UQ;J!sC':Q!#E%&!sa$VQ!v`'!#Dk-B!'ws'!sK$WO2Q3C!vV/XQ!#Df&!sG$YQ!vF&N!uc$C!vF2ZQ!#DY&!sT$[Q!v60C!v6&C!v62\Q!#DI&!s\$]!v1-W!v10^Q!#DD&!sO$_!v+-C!#DD/;`Q;W!s>%Q2:f5Q5jg02bAS;ag02bgS;b!xg'O2Q;MeS;cO1S;d!#7o'f0O2S;e!#OD$!sN%S;ff=Q!sO%g!sO,8O2S;hQ1Vf8!sO+ifEQ5jQ;aQ!t7%!}V%Q9DeS;jO1S;k!sf,@O2Q1Vf@!sK&S;lfMQ!sL%m!sL,H!sL%H!sL+nfU!t10!#9d$Q9EeS;oO1S;p!sc,P!sc%P!sK&S;qf]Q!sL%!-5h'RfX!sL%X!sL+sfe!sL&!-4h+f`!sL%`!sL+ufm!sL&v!sL,!#>M$f!#>L&S;wfu!sL&x!sL,!#a9$fp!sL+yf}!sL&z!sL,x!sL%x!sL+{Q5c!sE+Q1sf!$?L$S;|O2S;}Q1VQ;|Q:!x0$~O2S<0Q1PQ!s?+!#Na-!y_$<1O2S<2O2S<3O2S<4g02cHS<5Q;}Q;~Q;}Q<3g02d1S<6!s:$}Q5jp-0Q;}O2O3Q5fQ!$k#%VQ2:f!#]Q$2!s4%!#Wd$dWQ1Vf1f0O2O1i2N1y!sJ$N!sP%S<7Q;|Q;|!#Pa%;|O2Q:0Q<2g02e5S<8!t-&!s%/1W!t:/!s19!sJ$Q2:!s~%g02e[S<9!td+f>S<:Q1W!tg&4O2i2O1m!sc$Oi2P1n!s1$PS<;!vQ$X!$k?&XO2S<<Q9~Q<1Q!tl9v!tlFv!tl/Q!tg'Q<:Q1v!tb,!t]%!tX'=!w}%!sZ&!x-%>Q9}Q3Bg02fbS<?!$_6%!t&&hQ5h!tO:5g!#Tr&hf0O1!t9&2S<@Q4]Q3BQ<>O<OBOBS<AO<O6S<BQ9CQ9FQ9IQ9JQ9PQ9QQ9RQ9SQ9TQ9UQ9VQ9WQ9ZQ9[Q9\Q9]!#dC%!yy%C!#dC+<!$p:+<!#5a'!#4l%<D!#dC/<1!#dC3<E!#dC/!sh0!sF$Fp-0!wY38>Q5ng02gGS<Gg02h3S<H!xw%h\S<IQ2:Q4[O2S<JQ!s?'iES<K!s1&n!w7$!$EW'<LQ!sZ&YO2S<MO3S<N!s_%!s?'!$rs&S<Og02jOS<P!sr%k8S<Q!x-,R!sW'VO2S<SO3S<TO3S<U!#x0%kaS<VO2!u8+lMS<W!t9'K!s+$!t[+\O2S<XO3!tX1ZO2S<Y!s:'M!s\4!{7$ZO3S<[!#yN$Q<G!sT'T!sq1]O2S<\!sq-!s/%ZQ!uS$Q<RQ<OO3S<]O3S<^!st'VO2O2!#dX&!s9$!#d\+m9S<_Q2:!$fF&f1Q!s6%!s+/!sB'5!s6&!#e6$5O2S<`f5!sE'O4O4!s4/!sU+!sk3!se%4O2S<aO4S<bf2!t#03O2S<c!t#1O4O4!$h2'!#fD9!s=9g02mWS<d!#fwS!#et%!y=%eg02n;S<fQ5y!#f#&6S<g!#fqI!#gd$kO2S<hQ<fg02nbS<i!zP%oES<!#44$e!sP'1Q3J!$O1$!s8&2lO2S<kO3!#gL'S<l!tK+!up<ohS<m!upVyQ9u!tH&3~O2S<n!tF&S<o!saA<nQ5zg030LS<p!vd,!#7]$qQ10Q1!-87&O3S<r!uF'7S<s!uFB!s=;!xJW<rQ!x:3t!x:I!x/$Q!x&$Q!w}&rQ9sO3S<uQ<nO3S<!#l9+S<w!uKC!t;Ak!tu0S<x!suC!x]]<h!t4+y!smX!v2&h!xa&2oO2S<zO3!t'$!xz$!xo%2q!xj%{!t>+|g030oS<}!t+7f!wd$~O7S=0!#pr,!u_^!tv$9s!~?'4O2S=1O3S=2!t`'=3!soA=2Q5z!uK-<O3S=4!{2,=5O8!s$'!#r,:pB012;i2Q4__x!#>=$Qi2R4__x!#lW$Ri2S4__x4!s4$Si2T4__x5!s4$Ti2U4__p!#rk$U!#<a5;Hg031SS=6!#=q%=7!#Kw$f2!#N@'f5O2f3!#N2+!#Fw+!v2$8Q1Vf!$\T%=9O2Q:5Q!su,!#nY%f4!#]R'f3O2S=;f6O2S=<!s{,!sM$!#e#$!t0,5O2S==!s6'sf5!yG%=!-UT$f9O2S=?O2!#H;/!-@m%=!#K~$Q=@!#Gw%92O2S=AO!#@\1!s+812;!s+$Q!s+$R!s+$S!s+$T!s+$Uf0Q3?fFp+01EfEp,1Sp+01FfKf;p+01Kp+06jp+073O;!x8$9i2V!#s4$5!#tS$Vi2W!s7&!xf%Wi2X!s7&!#tS$Xi2Y!s7&!#tS$Yi2Z!s7&!y;%Zi2[!s7&!yF%[i2\!s7&!#tS$\i2]!s7&!#tS$]i2^!s7%6!#vM$^i2_!s7&!#vM$_O4i2`2H!sE%`i2a2H!tN%ai2b3H1!sM%bi2c3H1!t5%ci2d3H2!u?%di2e3H2!s@%ei2f3H!#y$%fi2g3H!#x8%gi2h3H!#wH%hi2i3H!#vX%ii2j2r!s2%ji2k2q!s2%ki2l3H5!tN%li2m3H5!tt%mi2n3H!#w-%n!sk'o3H!#wc%oi2p2r!s2%pi2q2q!s2%qi2r3H!#xA%ri2s3H!#x_%si2t3H!#x}%t!tr'u3H!#yZ%ui2v2r!s_%vi2w2q!s2%wi2x3H!#z8%xi2y3H!#zV%yi2z3H!#zt%z!s+$gi2{3H!#{Q%{i2|2r!tL%|i2}2q!s2%}i2~3H!#|/%~i303H!#|M$30i313H!#|k$3!t@%fi323H!#}H$32i332r!sE%3i342q!s2%4i353H!sX%35i363H3!tr$36i373H2!tr$!te&ei383H!#4>$38i392r!wy$39i3:2q!s2%:i3;3H!#4i$3;i3<3H2!tr%<i3=3H2!tG%=!sx$di3>3H2!tr%>i3?2r!s2%?i3@2q!s2%@i3A3H2!tr%Ai3B3H2!tr%Bi3C3H1!tr%C!sx$ci3D3H1!tr%Di3E2r!s_%Ei3F2q!s2%Fi3G3H1!tr%Gi3H3H1!tr%Hi3I3H1!uA%I!sx$bi3J3H1!t@%Ji3K2r!s2%Ki3L2q!s2%Li3M2H!tW%Mi3N2H!zf$3Ni3O2H!t7%O!su$ai3P2H!u{%P!s8$0i3Q1q!s7$Qi3R2H!tL%Ri3S2H!uy%Si3T2H!u3%T!s[$`i3U1H!s7$UO3O6O8Q2NQ5o!,QK$=BQ=BQ1!,Z#$?Q=BO1S=Cg0320S=D!$#4%FQ1NQ56O1Q4]O4g0330S=EQ=Bf0O2S=FO3!#71$g033RS=Gf0O1Q58O3O2i3V2bspB013VO2S=HeQ2NQ!tD/=CQ!t711sQ9wQ!$Hp$GQ8=Q!#OM$!$Hf~!$HfPE!$Hf4EO1O1S=I!$Hf@Q8@O3Q!$H\'E!$H\'E!$H\'E!$H\-!s|&JO4Q8BO4S=KQ8oO2Q55O2!wS&Q!wD,Q!w?&9wQ=KQ8uO2O3!#UT$!wA%L!$+y3vO4S=Me!$+y,wQ9;g034OS=N!sQ'!w=$2o!#:N%2OQ9?Q9A!#V20LQ9O!#V8<XQ9Y!#V>0^Q9_Q9`Q9aQ9bQ9cQ9dQ9fQ9gQ9hQ9iQ9kQ9lQ9n!#?e%!%8&2!$6<+!#F+t9s!#C2'OQ!#Dg93O6S=PO7S=Q!#De'=O!#BpB!#B0$S=R!uL&1PQ;ef1O2S=S!#@J%!s3$T!#?93US=Uf!%4a$p!/JU$=V!wV&6OO!t?%!#8r$<!s+$!#62$>!s+$?!s+$@!s+$A!s+$B!s+$!#5\$D!s+$E!s+$F!s+$G!s+$H!s+$!#5-$J!s+$K!s+$L!s+$M!%Auf<z!%<\B!$CM%oO2!%<d&!z:'!$B3$HQ4;O1S=WO2S=X!#\v+=W!#\v'!#CM$!sH%Y!#]%1=Z!#]%/=W!#]%3=[!#]%/!sh0!sF$\!{m~!{m1!{ps=P!#NI]9sQ<zO3S=]Q9uQ!#N-'!|=;4O6S=^O7!$?oJ!s}&!#O@,4;O1O3S=_!$?rC!|y/i3W4__p!#5Z$W!vc,1Pf1!#J>+0!#J>%`!#J>$!%eP%!sA$1!sA$!xf3!}J&pB113Wf0Q3?Q1r!}E&5mO!#D,$!}E~!}E5i3!#I|&!#?K$Xi3!#I|&!#>I$Y!#7[~!#7[2!zfB!z5W9s!#7A1a!sVD5zQ=]!#S?'!yEA!#74%1Qf0!#@a$b!#uz$=`!#O`%12;!%y5$O!#GY$!xL~!xL5O:!#AjI=KQ8sO2!%D:$1!#hy'!#>c=!$Xh%2O3S=c!#>k+!#>h3wO4eS=d!#>h,yQ9:Q5k!s|&!$EH%!su'S=eQ=eO3!sn4y!sn$f!sn-{Q99Q9z!#Ce&2!ub@GQ1N!,2M$!#A18!#~{+!uB,!xP$5Q!$FY+!t6$!%}},!s/+p+01g!tZ%!sC-!$Fg&!s8'!$Fm+!|b~!|bS!{sC<f!|K,!{qAS=g!uj+!{t$3!{e%S=hf!&JM+O1S=i!s]$!#?]~!#?]4!/$X-:0O2Q:!,P@,:0!#|2%25Q1V!sO1S=j!#[9$!sB2<2O2S=kO2Q<5Q25Q=j!s+$kQ<6Q2!s8$!#{[$25!#{[A<7!yg5!#w/%!vS+!#{F%Q!#vw$!yU~<CQ<DQ<EQ<F!yaT!#?,QO!#>nI!#f9%|O2S=lO3S=m!#=z21n!#=z$!#m$'=o!#elD!tNC!#8W%!#dp+!#>xBQ!#Hg&!#>\+!u&$!#HF&q!y]%=TQ1Vf1Q!#aR1!$X&$!#3W,6MO!$X%%!s+$!|6~!|6/pB213X!s+$YO4!#UL%5[Q!&4e,!#9HLrO2!$4J$!#Q$BzO2S=r!#6z-!#8N3{O4eS=s!#8N,}Q98Q!#P{+!|S-|Q5]p+02?!#6f~!#6f3=RQ!#N&'!/p;$S=t!x@0K!#N/~!#N/~=l!#N/I|!#N/3=XQ=ZQ=[Q!#L`~!#L`4!s%;Q!#Lx~!#Lx+=^!s@;!#LW95O6S=u!s[R6O6S=!tl<<~!suR8O6S=w!s[R9O6S=x!s[R:O6S=y!s[R;O6S=z!#I{W!#9%%!#P|B<O6S={O7!s$5!#Q4I!t5$!#PyQ!#Pq$i3Z4__p3!s4$Zi3[4__p4!s4$[i3\4__p5!s4$\i3]4__p6!s4$]i3^4__p7!s4$^i3_4__p!t-$3_i3`4__p9!s4$`i3a5__p10!s5$a!|5E!#RJ%f2Q1Pf3Q1Pf4Q1Pf5Q1Pf6Q1Pf7Q1Pf8Q1Pf9!#Rr%=!/H%$f:O2!s$5!#Rx+|!#RxA!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$af0Q3;Q25Q2xQ20Q2wQ1|Q2vQ2uQ2tQ1r!#7'-5mO!#6w$!#<E~!#<E?!#SW~!#SW~!#SW/!#Zl+eO3S=|!#BX'}!|1B|Q5zQ=m!#SeT!#B1$3BO2S=~O2S>0Q1VQ=~Q=p!#Sq+Q!#Jz~!#Jz:!#SlO|!#Sl;!#SM?}O4eS>1!#SM07Q!#Ro-91Q96!#Qd,Q!&4j$8?Q8?p+01Q!#QW%8?Q!#QQ'=I!#QK~!#QK==gQ=hf0!#on+WO1O1S>2!#Xu~!#Xu:Q3AQ8?!$ss3YO1S>3O2S>4O2S>5!#PC$8?Q>5!$MI/8?O2S>6Q1V!sC%O2S>7!#Ic$!s<+!t&/1H!0#h$>8O2S>9O2S>:O2S>;!#PZ$>6Q>7!s+$;Q<6!s/$6!#PZ%>6!#PZD!x^$!#PN%8?O2Q>5Q>:Q!$Lc^!$Kv'<<Q>4Q>9!$Kk_!$K:'<>Q>3Q>8Q!$K&M<@Q4YQ>8!uW&>8O2!$Jr$!#Rv|BQ1XQ>9O2!#m=+!s4$!#Fq$>:!#m20!#m//>9!#m/2!#m+/!sb0!sC$!#7lW!#S~p!#RV$!#Se/!#z5$!#80%><O7S>=!#AH'>=O8S>>!#RzKVf0!05E$>?!#Ro0!s;%@!#>U0S>A!#3+-Y!#3+$Bp+06T!#R~~!#R~O!#8LE=r!$]d$1Q4Y!#Rh=90!#|j0!#8V291O4eS>C!#8D,!%??'g035d!s{&3Ag036?S>DQ1Y!~e%=A!#T<$3S>E!#8L'!s7&F!zz&!s=%8?!$:v%!sq&Q!sl%=I!sl1G!s[%g037GS>HQ8!#SuI!||/!}B5!#@hi!zO%!&CB%61Q62!#pl%!#c?6>IQ!y}$>2p+06R!yn~!yn<O2!$%S~!$%Sk!#gTE!$IP+>J!$IPB!$%;,>J!$E/D!s+$!$DG&!#h6%!zK&K!#3P$f2O!/hI%f!ze'L!$Ac9Uf0Q1VQ>2Q1ZO2!xj%1Q!xo%!#w/~!#w/9O4Q!#ow-94O2Q=eO3S>M!~c45O4eg038ZS>N!~e%O2S>OO6!s$3g039;S>P!#Dy/!%L6$mQ9=O3O4S>QeQ>Qg03:BS>R!sB$!t<'FQ=KO3S>S!s[&95!s/'!%L}'!%MX'!%Mj'{!sA4!%O\'!%P1'm!#4b&!$4V2S>TO3S>Uf0O4Q!u-+FQ=KQ>UO4S>VeQ>Vg03;PS>WQ!%ZJ$!%ZG$HQ3GO2S>X!/]03!sD&PO2S>YQ3!t0$Z!sG6VO2S>[Q3WO3S>\!sG6ZO2S>]Q3^O3S>^!sG6`O2S>_Q3cO3S>`!sG6eO2S>aQ3hO3S>b!sG6kO2S>cQ3tO3S>d!sG6vO2S>e!/#9,S>f!sM6zO2S>gQ3}O3S>h!sG541O2S>iQ4!w;$j!sG64O2S>kQ47O3S>l!sG6:O2S>mQ4?O3S>n!sG6AO2S>oQ4CO3S>p!sG5!/e2%K!/e&$>qO2S>rQ1N!$;3%F!$YG%>sQ5;O2S>tO2S>uO2S>!u{$wO2S>xO2S>yO2S>!uh${O2S>|O2S>}O2S>~O2S?0O2p+05GQ>WQ>ZQ?0p+05C!s4$\Q>~p+05?!s4$^Q>}p+05;!s4$`Q>|p+057!s4$bQ>{p+053!s4$dQ>zp+04o!s4$fQ>yp+04k!s4$hQ>xp+04g!s4$jQ>wp+04c!s4$lQ>vp+04_!s4$nQ>up+04[!s4$pQ>tp+04Z!s4$sQ5;p+06BQ1L!$ac&!s$7!vt,>XQ1N!$@N+H!$@N~!$@NZF!$@N4!xT$S?1!$@NOF!$@N'F!$@N'F!$@N-!yR%!$@K%?2Q8pQ8oQ8GQ3MO1O2S?3O2O!/0^/>Y!v]&!sT&r!sT$!$#z$?4!sT4[!sT-t!sD4]!sr7!-%E$?5!sT4_!sT7b!sT%6!sT4a!sT7!-&n$?7!sT4c!sT1q!sZ-n!%^h'!u9$S?8!sd4e!sd-r!sD4g!tX7|!tX%9!sT4i!sT642!sT%:!sT4k!u-3?4!ty/;!sW4m!t,7=!t,%<!sT4o!sT62!u1&=!sT4r!sT-l!sD&!+PO4!s$/S?>eQ?>eg03;kS??Q?2!}K&>Q6!0Y@$3=3S?@O2S?AQ!&g9$?@Q1XQ?3O4Q8>Q!s=/3OQ?4!s=6UQ8t!s=6YQ?5!s=6_Q?6!s=6dQ?7!s=6jQ?8!s=6uQ8r!s=6yQ?9!s=540Q?:!s=5!&Y=&?;!sY69Q?<!s=6@Q?=!sp6KQ8lO4Q5mQ?A!#3C:!s$%S?BO3S?CeS?DQ?CQ>W!xP$rQ1Vp,1S!#wW$?EO2S?F!s@$!#Z}%!'BH%S?G!sP$2s!#}f%?HO2S?!&Ri$!&SW$V!&E0,!sH$JO2S?K!ss'|!sH${!sH0LO2S?M!sj'0!sH$~!sH0NO2S?O!sH'!$,Y0!sH%PO2S?Q!sH'8!sH$!#7D'!sI%RO2S?S!uL/!+Zs,2S?T!tG$!#7i'!%pe%_!#7A$UO2S?VO2S?W!sh0!0>H+2S?X!tE$1!sh2`!sh%YO2S?ZO2S?[!tR1Op+06G!sh%\!tR$!s8'Q!s[%]O2S?^!s[1!#90&G!t'%_O2S?`Q1VQ?_!#VB$?aO2S?b!#>t$?cO2S?dO2S?eO2S?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?l!y,$rQ?E!#~y~!#~y;!$Mr+R!#~i~!#~i;!uj&!uX/!uv5!$Sf~!$Sf\=P!$IPF!$2A'O7S?m!%b{JQ5z!s`,S?n!$SuI?o!#vH/QQ=`!0pu%S?p!#^2%!}U$q!$S}5?rf0!$IS+!x~~!x~>O4S?sQ>WQ?IQ?k!s/$GQ?H!$Y}~!$Y}~!$Y}D!$v;$7O2S?t!$Im/Q=PO7S?u!$YjT?v!$Yj+1QQ37f0O!0hT$?wQ!$Yg7?xf0Q1q!&\b$+06S!~i~!~i~!~iP!s%DQ!$1-~!$1-F!$0k<!$0PV!$05<!$/r<!$/W<!$/<<={!$03Q=O6S?!$0hR>O6S?z!#~uG{!$AE+7!$07?!#6dJp!$YX$B013Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$ai3b5__p11!s5$bi3c!s5$!#k>$cS?{!zRK!$/KQf!sX$;Q1Pf<!$$d$2s!#Jd<Q!#8h6p!$/IW!s+$b!s+$cS?|f0Q38Q30Q2~!$/^=!#41&5nO!#3q$!#9t~!#9t7}Q>WQ?KQ?jQ>WQ2uQ?J!$ls~!$ls~!$lsF5z!#9i1!#9fU~!#9f,V!%SA%f1O2!#9c8@0f0Q1z!#L$'p+06Q!#9g~!#9g:S@1!#9j~!#9jGQ!$$b48>Q5n!%ET,!%HZ%!%E4&Q!w0$XO2S@2Q<YO3Q<SO!%E8&!yN'O3S@!%E7'!%Dz5<`f6!%C_+S@4!%D'16O2S@5!sJ16O4!%En'!%Du&3Q<aO4S@7O4!#;_Z!#:5o!$TMH!%>o%q!%Cn&8O2S@8!vc$!#9#-S@9Q=z!#8u3!#D+s2@O2S@:Q9uQ@8!tJ+;Q={!tDz!%E--IO!%<]'@<Q?y!tA\<yQ?z!sdE!whAq!th,!%Ew&2S@=!#4N&!t&l2!t&+>!ut+?!#>G/S@@O8S@A!%>~H!s+$Q!s+$!11:$S!s+$Ti3d4__x!$Fx$dp!#>}KS@B!#35J!#>43!$Zj'1vQ1Xf!'WE%!%=d%!#=|%!sL%2@f5O2f;!%=v,f7O2S@Cf=O2S@D!s=,!~o$Ef?!$G:%X!s7%FQ@FQ1Vf6!&@E3!s+>!#8X&!%>993dp!#?[KS@Gf0Q=VQ=tQ2CQ3>!$Gf4!#\R+!#_Y$!#^K'!#^2'!#9}+5np+06Lp+06Np+06R!0sG+D2O!#9b$!#}8~!#}86>WQ?MQ?iQ>WQ1|Q?L!$HZ~!$HZQ!}=^s!~13!#?TDS@H!{V$!z=$0!#?D3S@If0!xN+!x$%!$/}~!$/}:S@J!#R$~!#R$MQ!#??AY!#??/@2Q<M!#?4<K!#?4>a!%[m-S@L!#?4'<`f3!s@/MO4f!$`]'!#>r[!#RC~!#RCH@9Q!$Yl+S@N!#>_]@;Q?yO7S@O!sg[<Q?zO7S@P!#>k~!}1$IO2S@Q!#;x'R!#TL:?O6S@S!v1-@@!#<6`p!#T#WS@T!|,N!$[oA!#<A,3!#<A'S@U!$\$0!#<H+4O2f<!s7%@Ef>!$Dg%=!%x<$QQ1Xf5O2Q1Vf5!#<',S@V!#<$\!#TWTS@W!#<-/=!$\t:!#<42!#<''{!#<'?!#;}~!#;}DOQ?hQ>WQ20Q?N!#;}~!#;}3@HQ!#:+$~!#:+'HD!#:+~!#:+=X!#e-~!#e-S!}'3!#9N9!#Pn&2Q!#9%%!s=%@L!%nN0!#96~!#96~!#dS=?!#R:p2QO2S@Y!#R:5ZQ?z!#d9;!#97n{Q9uQ@Y!tG+[Q!#8i/!#;3S!#9j9@O6S@\!t#]!#:k;AO6S@]!#:k~!#:kG!s+$a!s+$bS@^!|xT!#gIGQ@Uf<O!#g:2!#;G%!$/i$f4O2!#:m&@E!#:m$PQ==fBO2Q!#:]~!#:]4!s+$!#h6%S@_!#:i+EQ3<!$pe@!$+g+!#O}8!#:o'K!#Ot2O!#7&$!#:o~!#:o:QQ?gQ>WQ25Q?P!$+\~!$+\<!%+L0N!$+a~!$+a~!$+a~!$+aA=oO7S@`!#\[/!#k,G@a!#r_-=qO2S@b!#qf7S@cf0Q25!wr~!wrJO4S@d!zz$SQ?f!zz$8Q?Rp+05L!#~-~!#~-V!#658!s%+!#SD2!&1w'X!#ko3Y!#SK%!#SO5!#SL=!#A&&8Q@5O!#kW+!s=,!#ka$8O2S@eO4!#AM,!sO97O2S@fO4f3!#T;+4!#T;-g!#Ay]!#A'~!#A'-?!#T1<S!s@<\!s@<]!s@;!#>:9BO6S@h!s[RCO6S@i!#CM`!#Sw%JO2S@j!#CB3k!tI;DO6S@l!#C]2!#CcH!tgG!#mJ$wO2S@m!#E8&yO2S@n!tr%@j!tr+o!#W4|@!$:w'@p!v$;EO6S@q!ulb!t=&!%+%&S@r!#YY~!vl$kO2S@!%ZY'@t!uV;FO6S@u!#qd^!t#:GO6S@v!#Fm-!#oj'!#Fq`3di3e4__x!%7`$ei3f4__x!%7`$fp!#G;c!s+$ci3g5__p1!%9M$gi3h!s5$!%9N$hS@w!#8Ye!$0,<Pf=Q1Pf>Q1Pf?Q1Pf@Q1PfA!#\1,f5!#qD&B!#H62!#H<&!sO$7f8O2f6!#qQ-9O2S@xfEO2Q@xQ1PQ;h!&U+$!s0$J!#\F'8O2S@yQ@yQ1Vf8!'2p4@z!#Hs=!#I#M!#q`$3e!s+$fpB!$2Ih!s+$g!s+$hS@{!#IK+HQ3:!$2[@Q2GQ2FQ2=!#A/+!#rR8!$P{'!#I]'Hp+06Ip+06J!#r]9N!{N$!#Im~!#Im:WQ?e!s/$TQ?V!$3R~!$3R~!$3RC!$%7$!$3Rb@|!$F:/2@!$3RA}f0Q2C!#ce,+06L!#LD~!#LDB!xF~!xF|!$R#B!$B#$!$-k%B!$,G'!xN-!seC!'6i'?U!se,!y$J~!$A-/Qf0!tR%2!$R,$?U!%Hc6SA0f0Q2A!y/~!y/K!~c&[Q?!#M_$XQ?Z!$?7~!$?7~!$?7D{!~cgA1!~c0!#]O&!~h@A2f0Q2E!#[^,!%]T~!%]T?!~h~!~h~!~hT1b!~haY!~hSA3!~h4!2\Y$!~h&!%TM7SA4f0Q2D!y/~!y/K!~h&^Q?c!s/$\Q?]!#a<~!#a<;1Q!$il%ZO!2Pe$!s5,p+06T!|D~!|D~!|DMQA3Q!y,$!$m&-ZO1!v#~!v#M!y<&bQ!%+C$?`Q?a!y<~!y<>V!$o_+ZO1O1SA5!$oT$A6QA5p+06U!y@~!y@b!uq/!v75!#6^~!#6^A><!#6+,><!#5RJ7!#5R->?O2Q>@!#5D68!{=+A5O2!wn~!wnDO4!%2g,SA9!%2d5!#Rx%g03>;SA:!%2f%I!%2f~!%2fZG!s6+?_!%2W@SA;!%2Z1G!%2Z'G!%2Z'G!%2Z-G!%2Z-A<Q8bO2SA=O2Q1VQA=!$qy%!vQ/QA:QA<Q8cO2SA>!sO&>!sO>dO2SA?!sO&?!sO>eO2SA!&`i%A@!sO>fO2SAA!sO&A!sO>gO2SAB!sO&B!sO>hO2SAC!sO&C!sO>iO2SAD!sO&D!#Js$!sO8jO2SAE!sO&E!#?Z$!sO8kO2SAF!sO&F!sO>~O2SA!'O,%A!2d4$O2!%0i;SAHeQAHeg03??SAI!si$>Q69!%\+$O2SAJQ5`!%\:%8bQ1p!%,H$!s=0c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9iQ?UO4SAK!s@4jQ?YO4SAL!s@4k!s@&M!s@4~Q1ZO4Q5mQAJO1SAN!|_;OO2SAPeQAPQ>WQ!#J7+R!|r,I!|r+I!|r+I!|r/I!#:a$QQ4Vf0O6SA!'Q9%A!+jA$\O1SASO!%k]&2SATQ1P!t:QAQ!%j?&!t0%U!t0&U!#E~%!t$'V!t$XW!s{%!&Nm%AW!s{2X!s{XX!s{%!'k#%AYQ!uz1Z!%-P$A[O2SA\O2!%8U$@HSA]!t',f0!%[D$22!tN/g03A`SA^!sN1SA_!t9&_!t90eQATeQ>WQAVQA\!t5%C2SA`!u0,!t5<DJSAa!sN1SAb!t5&b!vE0eQAV!t5%XQA[Q2:QA`!v0,!t09QAa!sI1SAc!t'&c!t'3X!t'%ZQ5;!t'$]QAQ!s|;^!sB&SAd!su&d!v13Ze!#<1,!xN2g03E\SAe!#;{%K!#;{~!#;{ZI!%Gc4!2c1$!%G`N!z}=!#;x'f!~3%3SAg!vi&g!vi0!|%3AeQAf!}b-3SA!'V}%Ah!xA0!s_:W!sZ%i!sZ&i!sZGX!sZ%j!sZ&j!to1!#97+SAkeQAkeg03FaSAl!xN&J!xN~!xN\H!xN5H!xNESAm!xQ2H!xQ+H!xQ+H!#7c-!s|$O4SAn!x`$Q!#9@14VQAS!s=6!+uZ&b!sB6W!s=9X!sp%!#:&+SAoO2SApeSAqQApQ>Wg03GjSAr!%[1%JQAfQ5`g03I2SAsQ2Xg03J8SAtQ!+,v$59O3SAuQ2hO4SAvO4SAwQ1PQ!sh3Q!sc$QAt!+,d%!%?x$!2O}%AxO3SAy!sk&zO4SA{!skBrQ!'Kh$3SA|!s^&}O4SA~!s^B|Q34Q!t>$B0!s^%B1O4SB2!s^BzQ3BQ1KO3SB3!s^&4O4SB!-NR$SB6O2SB7O2SB8O2SB9Q>W!|1&56O2Q1QQ5:!%kt$!$2xG!#OH~!#OHE!%6X,!#~\E!&IQ155O2O3SB:!#^@O!tz&?w!vU&1sf1!sq%!#^75!%780U!$=@~!$=@`!x6SB!',B'B;!%z~+9!#a>$Q1R!yY$!#{w/B<!%{%/92!&i23B=!&i20AO2SB>!vs-:SB?!#e[~!#e[T!%DF,!zGI!zA39!'@#$u!&OW,!zDO!#e[,!#Nf%!&;2%59!%vs%!zR9QQ3!,oy$!,m$%p+06W!z\~!z\<p!%{^/!#=F+!&4g$AfQ8oO2SB@!|p&!uV%QB@!uW,O2eg03K>SBAQAfQAuO2eQ2Xp-0g03LCSBB!#5t&vO3g03L`SBC!#6=,g03MdSBD!sL-SBEO4Q!sv%BEO2!+yI,101eQAweSBFQ>WQA{QB8!#6A,8O2SB!+0p$sQ57QAx!tt&SB!%F}7!}K/!}?%!#aj4!}E/!#6OQ!{w6!$@50!s632!$@E%!~7$IO!'JH[Q<y!$8Be!'FQ'!#tl/SBJO8SBK!$6s\=^!sy/3!$6PO!'>^,=T!+7$'!vO%!%y%%SBM!s/%Q1PQBLf3O2SBN!#8}+!&<w%2!$2G?!%U,+Q57f<p+06TO!'5A$!#95~!#954:4Q:8Q::Q:;Q:=Q:?Q:AQ:BQ:DQ!+'<2FQ:HQ:IQ:JQ:KQ:LQ:MQ:NQ:OQ!+$e2QQ:SQ:TQ:UQ:VQ:WQ:XQ:YQ:ZQ!'~62\Q:^Q:_Q:`Q:aQ:bQ:cQ:dQ:eQ!'{_2gQ:iQ:jQ:kQ:lQ:mQ:nQ:oQ:pQ!'y02rQ:tQ:uQ:vQ:wQ:xQ:yQ:zQ:{Q!'vY2}Q;2Q;3Q;4Q;5Q;7Q;8Q;9Q;:Q!'s91;<Q;>Q;?Q;@Q;AQ;BQ;CQ;DQ;EQ!'p:1;GQ;KQ;LQ;NQ;OQ;QQ;RQ;SQ;TQ!'lg1;VQ;XQ;YQ;ZQ;[Q;\Q;]Q;^Q;_Q!'j80Q;dQ;fQ;gQ;iQ;kQ;lQ;mQ;nQ;pQ;qQ;rQ;sQ;tQ;uQ;vQ;wQ;xQ;yQ;zQ;{!#4><!#429B;QB<QB=QB?!$=;5!$N_2Z!'Z~9WO2SBOO3SBPQ!'[g$!${32BQ!#4bI3!$N?73Q<cO4SBRf2!$h{-O!$h}[oQ=uO7SBS!#3~Cw!#4HY=vQ!'NU/!#?/NAx!#?/3SBT!$D\W!$D-0!xQ5BNQ!'Kw'3!'Kw+2O2SBUf4O2SBVO!'Lt+f6!#=l&sf3!'$+$2sO2f7!#@>,3!#;o-W!#5n1!$A=<!$@w/!'$e&Q1Vp!27/$qO2SBX!s3$p!'KA'!'K?'78O!#6G$!s+%V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!,T/$g!s+$!,S\$!&P@$j!s+$k!s+$l!s+$m!s+$n!sJ-o!s+$!,T_$q!s+$r!s+$s!s+$t!sz-u!s+$v!s+$w!s+$x!s+$y!s+$!'Gu%!s+${!s+$|!s+$}!s+$~pB21!'F`%!'GM%!s2$!'BE$!yV$!'Gk%!'D>$!yb$!'F}&!s2$!'C^$!vn$3:!s+$;!s+$<!s+$!#:I$!v2$3>!s+$?!s+$@!s+$A!s+$B!s+$!#:O$!vb$3D!s+$E!s+$F!s+$G!s+$H!s+$!#:U$!w:$3J!s+$K!s+$L!s+$!#E4$N!s+$!'E8%!s2$!'E2%!s2$Q!s+$R!s+$S!s+$!'Ds%!s2$UQBHe!#En8sO2SBY!,E\'!#En$Y!{/,O2SBZe!#Dt%AyO2SB[!#Eo%Q!#Ej+zO3Q!#Ee/Q!#E`+zO3SB\!#E`+\!#E`2SB]eQA{!#cu$~QB7!'#}0!&rs,p!'|]&!|r&^!#d<%5Q!%nv$B^!#UE~!#UE2!%nv5T!#Ry~!#Ry~!#Ry3!#;f,!#X=t!%n9I=|!#Pa\?p!#PS'3BO2SB_!#PV=!%m~'V!#PK~!#PKI!&x}0!}i6rO2SB`!+-5%!}i'`!{~,O2!}f+|!#PT'!}c-}!}c>}O3SBa!}c,a!#PE5~eSBbQ>WQB2QB6!#PE+!,>U$5!+IS%Bc!'`%$BdO2SB!}w&QBc!#;j-f!#P[H!}eY>!tY,!+\]&5]O2SBh!+\`+Bc!#Z}2i!$l_:!#>x+!#QE;BI!#C\34!#C\&a!%?c-!#QH]!#aVK@!&h'%Bj!#Q42!#Q/$k!#CeY@tQ=v!$ab_~!sdE!%R_,=3O8SBl!$ah]!#D8&!x55!#R&'3!#3'%mO2Q!#RU-=8f5O2SBn!s3&7O2SBo!s^$Xf4!}4&!sh$4!{T&pO2SBq!#D&7!#D0<S!#D6-!$]<+!$\g/!#q%&Bcf4p+06Qp+06U!$\?%:!u}$!#4d~!#4d9Q:3!|u,!+KF,5!+WJ,Bc!+KF$!sN+!+KF-BtQ:9!sA,!+KF0B!+KF%B!+KF1BvQ:<!s[,!+KF0!s[%QQB!+KF1BxQ:@!s[,!+KF,Bc!+=/-BzQ:C!sN,!+KF,BsQ5!+WJ+B|QBc!s=&!#V5P!#W1L!#V_~!#V_~!#V_~!#V_~!#V_<p+01F!+=e$B}!z`+p+01!$9m$!/=b$!+=k%B~!#W6g!$mcD!#V\a2Q<cO4!#:8R!#V:D!#8b:!+&/IBjQ<fQ!+%k-C0!#W3\!#:$:!%BW~!%BW{?!'18X!#>Q'=l!$~?2C1Q@S!$}z?!#Ywg!$w#R!{jN!#Zg+QBmQ!#ZT4!&#k?!$vd,!#JO%3!'00$2sO2f?O!$B#5Q!#ZzZp!$tsQ!'0gC!#3}$M!#:H$C2!s3%!%6g,1N!#[o$Sp+07@O!#>:$!#>d$!#[Q;i3i!'~`%!#Y$$ii3j!s7&!#Y3$ji3k!s7&!#Y>$ki3l!s7&!#YI$li3m!s7&!#YT$!#[R$!#\NYi3n3H!+%m$3ni3o2r!#Z9$oi3p2q!s2%pi3q3H!+%_$3qi3r3H!+%}$3ri3s3H!+&C$3s!sk't3H!+&x$3!#\e$!#]U~!#]U~!#]U~!#]U~!#]USf!#]U9|O2SC3!#]U0C3!#]U/C4!#Rm&B0O2SC5!#Rp3B1!#Rp<B1O3SC6!#Rp'C6!#]U3C7eQB2eQ>WQB5!$^i%Bh!t[&!%]L+K!&xN&!$3X~!$3Xj!&sa,!#Q$E!'9w'!#ZAO!'v;&QB_!#Z79!%IY1P!#_D~!#_D~!#_D~!#_D3!%IF,!#q1N1K!$1:`@!,8O$sf!{Q-!xC8!%J&1R!$0~~!$0~\zO2SC!+d2&!#3_&8!uQ,!#_K+B3!#_K5B4!#3Y=4O3SC9!#3Y+9!#_K4B5!$N,$SC:!$N2&g03NASC;!sz/!$Z^$!s}$O2SC<QAvQ8>QC<QAz!s/'}!s/&B1!s/'4Q5mQC<O1SC=!$G1,C>O4SC?eQC?Q89Q6!s%$?@Q2:O2SC@Q5gO2SCAQCAQ69Q!s7$p-0f0!sM+p-0f1g03OJSCB!,Uh%5`Q1=Q5gQ!+2?1Q!$Jb~!$JbZO!$Jb4O!$P2SO!$J_'O!$J_'O!$J_-O!$e8-CCf1O2f0O2O1f!+c<$3u1si3v1kn200112N00012113u13vi3w1a!s?%3w!s?&2N12PpB013wSCDQ5`!wc%Q5`!w^%!$Ir$O4Q4]O4SCE!xv$A!sN7sQ34O!,Ns'O4SCF!sS=rQ1R!s{+G!sN=|!s{4H!sS=zQ3BO4Q4YO4SCI!zg$AO1SCJO3SCKO3SCLO3SCMO3SCNg03POSCO!z&&6LQ!0=;'9}fw!'@4%9}O2SCP!#6I3!#RS%!#6N'!%+|E<e!#d{&!#5o9Q1!4Lo+3B!'_u+SCQQ9!2-X,!#I$$RQ25!#h[+7!,Jd2CSQ9>Q!-&t&CT!sN'4!,Fs-7!,Fs2CUQ9>!--91CVQ2u!sZ,6z!sZ3W!#;,&>Q!-,<&CX!t0'0!t>01!sb3YQ9>Q!--z&CZ!t2'{!s\/6|!s\3[!#<AN>Q!-+j&C\!tV'9!td0!'D61SC]!#<k&!$>w:>Q!-21&C!,M>&6v!u&0w!sz3_!#mx2!#43'!sn%`Q20!tb-3!sf3a!#=}0>!#5&+!sf%bQ1|!tN-~!sf3c!#yo%!#>V@!#UwUg03QZSCd!|=$sQ?tO3SCeQ9uQ!$O}'!#?3FB:Q<e!#V_%!s7$Ce!sr$!#?6&!'VmJQ4Hf0!&b$$Cf!&$|$55O2SCg!#<z+g!#uG$1sQCf!sQ$!#fi%!+'x%2sp!'R&~!'R&:p!#??,!s8$!$0_GO:Q!#;wCL!#;w~!#;wZJ!#;w4J!#;wSJ!#;w'J!#;w'J!#;w-J!#;w/h!+G23O2SCieQ!s&&SCjQ89QCAQCDQCFQCMQ!#8p'58Q6xQ58!$_u'5h!#:6'1SCkfC!#9&%CkO2SCl!#9&f5{!#9&M!-:q'!#9/+m!#mGN3!#5'+n!#qD+6v!#qD+6w!#qD$!sN+o!#qD,CpQ:9!sA,q!#qD/C!,`h%C!,<I$!#pg'CrQ:<!s[,s!#qD/!s[%QQCo!#qD0CtQ:@!s[,u!#pt+6w!#qD-CvQ:C!sN,w!sN,CoQ6v!sN,xQ6w!s=&!#nP~!#nP~!#nP9!#maQ!#dN22!$Eh7M!$Eq2BO!$Ez3OO3SCyQ<T!}o+!%mWK<cf5Q<bO4!$EN-!%m;95!s65`O!+xI1!$F/\~!$]WArQ2:Q4pO2SCzQ5z!$St+SC!&WZE!#oPa!#<`$!#kd%8Q<zO3Q5{O3!+ro5@>O3SC|QCz!+wY-C}!#p#Y!#ZtE!%g+%zO2SC~!v3'D0Q=w!v6~!v6%@8!ux-uQC~!uj/D1!sk+!uSW=2Q9uQ!+qP'!#@fF=2!w\%!#@f'=2!#@o&!x/$@>Q9s!x%&!#@|,SD2!&0lm!~581Pf5Q=9O2!#oj+4H!$,f$2oO!-M9,Q!+pM-PQ==f8!s[-f6!#8o'f4O2SD3f7!+q{3BpQBp!$9$+!-R{,!s6'sQ4Hf5!$/?$!-Ob'2O!$['4!#pEB!&0Y5f0Q1Vfb!#8V$D!4rt%f[O2SD5f[fbp,1Sf\fcf:faf9fh!+pY&!s+$!#C6Q!#iT%!#j+$!#j\$!$\b$~!s+$x!s8$!#kR,!#ll5!#l`,!#kR-!#ll5!#l`-!#kR-!#ll4!#l`-!#kR-!#ll4!#l`-!#kR-!#ll4!#l`,!#kR/!#ll4!#l`%!#F&@Ch!+KP8O2SD6eQ!s&'!#B~+GQCL!$H~0!t+7f0!#Cq'!{z$5!#CY'!s\%!2sH$!#UM$sQCPQCQQCRQCSQCTQCUQCVQ!#RA'CXQCYQCZQ!#Q9OC\Q!#PaCC^Q!#P11C`Q!#O[1CbQ!#O,`!+R`B!$Fs%!+R`Q=bQ1QQ=~!+RX~!+RXMpB!#M]Y!$F{0!zgB!+@o1O2SD7eQ!s&&SD8!ze-HQCK!#Je+78Q7;QB!-zm+Ckf6QClQCm!,Ts0qO2SD9!#HW+!#rl+!#H]&7!,nm$!sZ3:!#Hc,D;!,T]0!sG$<!#Hi/D:!#Hi$D:!#Hi0D=!,TZ0!sa$>!#Ho/!sa%QQD:!#Ho0D?!,TO0!sa$@!#HM+7!,ng/DA!,TO0!sT$B!sT,D!+L|,!sZ+CQ77!sC':QBrQBtQBuQBvQBwQBxQByQBzQB{Q!$;q23!#[U'DD!v{,79!vu-:!vu%!sN+!,\5-DFQ:9!sA,G!vi1!%H1%DE!vi2HQ:<!s[,I!vc1!,\1%D!,\11DJQ:@!s[,K!v]-:!v]0LQ:C!sN,!,of,DEQ79!sN,NQ7:!s=&!$;~~!$;~~!$;~?!#LZg!#Lf5!,GG98KO2SDOO3SDP!&gq3MQCy!#Lf&!,F~98LO2SDQ!#Mk3[!#Mk,]!#XG,!,Fx%!&<nMN!#N=<!#N?9!$=3,!#NU3!$zu$9O2SDRf9!#NX,9Q<`!s,%!sj09Q@f!#t+$!#Nz9!sW34Q@5!sU$3!sOB9Q@eO4SDS!$R+_!,FmJ@m!#Mh3!,FX&36!,FS,3xO2SDT!#K4/U!$>yZz!#Q0F1mO2SDV!#Q00DW!#Q0~!#Q04m!$=n$!#Q0:=O3QDV!v30X!#Q,~Q2:Q48O2SDY!#NcGDY!v]0O7SDZ!v]~!vW0<e!vR/C|QDY!vG0[!vG}C!+|6&SD\!'0/G!#TCbm!#TC0!#W//D]!tLC!x1AT!+$K0D^!#U:e!wk&>Q=1O3SD_!#UHMD_!#UHA=!#UH9`!&?G-!#UP`!'03$3e!s+$fi3x4__x!+Ou$x!#UpD!s%/!,H7'!,G@'Bf9O2f5!#U:/f:!&<S$!#A,$!#VO26!$FU$!#UJ/!#V/$5O2SDaf:!#V/0@xQ1Vf!#@`&b!sw/1s!,m4%!sj,6O2SDcf;O!,Ip5:O2SDdf?!#WV-:!sa,7O2SDef<!sa/!sJ$;Q!,IV-!tB$4O2SDfQ1sf9!s3&!#sX+Dg!uS1!sN$Q4Hf:f8!#WwO!#X7Y!&?i43x!#XO4j!vo&!$>^$Rf\O2SDifHf\fcfjf!//-+f]fdfkfMf;fbf:fif9f!'Wv%!#NX$9!#MzV!#XgF!$FU%!$Ek-!$G,4!$Fy,!#Y?~!#Y?~!#Y?~!#Y?$|!#Y?9jeQ!s&'!#QX+IQCJ!#QX+!#NH'2|!+PW%>3fc!+HE&3!#Du+!#u0_xQ!+I;%SDk!#6['!#u;D>8!+h6,!#ZE~!#ZE~!#ZEB}!#h#G|QDk!$Al%!+YKQ>!5^t&=~!vo$!+Y?~!+Y?HpB!$%2tChQ8zO2!+HL-O2SDleQ!s&'>N!{h%O2O6SDm!+<&,R=SDn!t$&Ch!$9%%CEQCNO3SDoO3SDpeQDpQ5jQ5o!$8v$DqQDoO2SDrQ1EQDqg03SCSDsQ1cg03TJSDtQ8VQ60Q8>Q2XQ2h!s/?5mQ2X!$%<+SDuQ8>Q1?Q?@O1Q=EQ?@Q8u!#Ow$!s<2!,/x'Dv!sD6z!sZ1!sJ790!~C%!s<&!$&j-SDwg03U^SDxQ2UQ?BQAOQ68Q!$,4~!$,4VK!$,44K!%eiEDyO2QC>O5SDzO7Q!xX%{dQD{g03VjSD|p,2fxQ1cQ!x<%DuQDw!u}&C>p+06N!v#~!v#VL!v#5L!v#G}Q8@!$06+L!$06'L!$06'L!$06-L!%hh%D~Q8BQ2!47T%6MQ2Wg03X5SE0Q8GQ2aO1SE!t`$?@Q8J!-kg%!s4$?;!s/'3!sF-XO1SE2!s7-YO1SE!sH/ZO1SE4!s7-[O1SE5!s7-\O1SE6!s7-]O1SE7!t='!sb'9!s|+!-nU&!s4%l!s`,8O!s=,JQ8P!s40Q!s40R!s40S!s4,t!tF'!tq'?6!tF-X!s]0!s4,?!t}+8!sF'r!s8'9!s/':!sa-^!so0_!so,<!s/'=Q5m!~?%3!s$ISE8!sA=9Q5mg03Y>SE:!#?\$8~O1SE!xD$!&'e2!/`iR!s%-32O1!s$GSE<O1SE=!&+w7!s=8d!s=9e!s=9f!s=9g!s=9h!s=/!&+f'!&+U'!&+D8HQ31!$9t$!%rF3!v`%E<!u`%>!%rS<!sB8W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=88K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9!w{98!w{98!w{98!w{98!w{98!w{98!w{:^!s=9_!s=9`!s=9a!s=%!&4s:!s$cSE?!tA$sQAu!s/'y!s/'|!s/&B0!s/'3Q5mQAs!#A8/E@Q5m!$^:%AsO2O1SEA!sN'Q!$^U$CAQ?@O2SEBQ5`!s4%QCIQ90!uh%!s=0H!#C8'!sB5GQ8z!s=6F!sY>EQ8uO4Q5mQEBO1SEC!u1/DO9SEEQ>U!#G\&jQ69g03ZDSEFQ5o!+Z9$2SEGQ5`Q!s9,Q!s[$O4SEHO2Q1EQEGg03[MSEI!#AB+60!#AE%!#DJ4D}!#B6&EJQ!+[H&8QEHO3dQ61g03\NSEKQ16f0O1Q16f1O!,X}$EQ16f2O1f1f0O!,lb+\lSELf3f2O2Q!s/$!,P_$EM!#Ze-QEL!1Ah%!s/$0O2!sh%16f3O1f!%uV%1000SENQEM!sB&4O1!t$$!sB&g03]Vf2!tO%f0n20!$d_&12!s-%0i3y2b!+#i$yi3z2b!+$+$!0O'$PSEOQ!uR4ENpB113y!s+$zpB1!sO$Pf0Q1<Q2VQ1NQ2UO1SEQ!,IH&UO!5M2&EL!sK%!uO$Q1<QEQO2O3d!+cD$3BSERf6f5f4f3f2Q9zQDqQDo!s+$!#LC&!$O?$O!$O?~!$O?ZM!s6,!#F0&!5kR$!$O?NM!#F/'M!#F/'M!#F/-!sy$O!$O?%ESf0O3i3{1l!x#${SETf1QDs!{C6EJO7f0O6O!/_q/g03^:SEUQESg03_?SEVQEEO1SEW!zv%PQ!5zS&Q!5zN$3`CSEXg03aKQ?Bg03bSO2SEYQEWO2O2Q2hO3SEZ!zR$!/?<,Qf!}V$[O3SE\!#aV,0!tS%cVSE]!$km%NQESQEEO4!/@v:O!#Ht%!5o-$SE!/qM-!+RV$!uD$dZSE_!uD&`O2O1g03e\SEaQES!se$g03fcSEb!sJ&cO!/Hm&!#cv&!/@}$!/BY/EU!zB&P!zB~!zB\N!zB5N!zBTN!zB+N!zB+N!zB/N!zB0dQ!yB0!xi5!/\_%SEe!xf2Q!xa+OQEd!xa@!/^9%6!/^9%Ef!xa5dQ!xT%QEaQEd!s|&!xB9!/GsF!4eU%6!4dL$SEg!/Gs3!4dfE6!4df7SEh!yt,SEif0!ys3R!ys~!ys\P!ys5P!ysTP!ys+P!ys+P!ys/P!ys0j!ysCT!#3^$kO3SEl!yv<QQEj!yv@!1dC%6!1c:$SEm!yv5j!yv/j!s|&!yv3!x40S!x4~!x4\Q!x45Q!x4TQ!x4+Q!x4+Q!x4/Q!x40nQEWf1!x451F!#A8$SEo!x=&U!s5%pO3SEq!x=<RQEn!x=@!0di%6!0c`$SEr!x=+1!x='n!x=/n!s|&!x=1!#3,F!#[x&!4kE$SEs!#3,3!4k_E6W!um%t!#304!/^u-Evf0!yt,U!yt~!yt\S!yt5S!ytTS!yt+S!yt+S!yt/S!yt0wQEWf3!yt86!vv%x!w,&!1jj%SEy!yq<!v|'V!v|~!v|\T!v|5T!v|TT!v|+T!v|+T!v|/T!v|0z!|w@!1p9%6!1o0$SE{!{e+4!|w'z!|w/z!sS%!|w3!x$57!x$%|!x$&!0g|%SE}!x$<V!x$&W!x$~!x$\U!x$5U!x$TU!x$+U!x$+U!x$/U!x$0~!x$@!0mK%6!0lB$SF0!x$+5!x$'~!x$/~!sS%!x$0!#5wF!4vs%6!4uj$SF!/fS4!4v+E6[!x}$F!#B%4F3!#5w,F4f0!y_39!s`%5QF2O3SF6!yV<Y!yV&Z!yV~!yV\X!yV5XO1O1SF7!yYPX!yY+X!yY+X!yY/X!yY/F8!yY@!1xG%6!1w>$SF9!xI+8!yY&F8!yY-F8!sS%!yY1!wI/Z!wI&[!wI~!wI\Y!s6+>B!w:PY!w:+Y!w:+Y!w:/Y!w:0:!w:@!0rd%6!0q[$SF;!w:+9!w:':!w:/:!sS%!w:-!}kG!4}n%6!4|e$SF<!}k4!4}#E6!4}#7SF=!}h,f0!xk,\!xk&]!xk~!xk\[!}65[!}6%>!xzP[!xz+[!xz+[!xz/[!xz0?!xz@!3=+%6!3;{$SF@!wl+<!xz&!vp%^!vp~!vp\\!vp5\!vp%A!vpP\!vp+\!vp+\!vp/\!vp0B!|'/B!v\%!|'0!w19!0ws%6!0vj$SFC!w1+=Q1N!#~^$FD!sH,O4SFE!,Zm+!s{-!sa3!wl+_!wl~!wl\]!wl5]!wl%F!wlP]!wl+]!wl+]!wl/]!wl0GQE1!wl+G!vu%5mQE!t=$SFH!wtB!03o%6!03o%FI!w9+>Q!wl%!03o&!#4J$ef0O1QFEQEOQ!#iB'bQFD!#i:&a!#i:2b!#i:'FD!#i:0FJ!#?b&G!sP$aQ1LQ1M!s2%O2dO3SFKQFDO3SFLQ9zQ1=QFDQ1=!uC;!3<z%6!3;q$SFM!uC+@f0!s?,O4i3|1!'d5$|SFNf1Q2bf0O6!s~;a!s~&!6;E$SFO!s~+?!#82%!6;_&g03gfSFP!#9,C!0|g%6!0{^$SFQ!#9,3!0{xE6!0{x7SFR!#9,&SFSf@Q>W!|e1!v5-!t:&!3?B/!6e',@O3SFT!tJ01FfB!#DV$U!tS&!3?[5SFVO2SFWf0Q>WQFTQFVQ!,6R%!sk'@!,NQ$F!,NQ$SFY!sD3PO2SFZ!,NQ$F[!sD3!t-$\!,NN$F]!sD3ZO2SF^!,NK$F_!sD3`O2SF`!,NH$Fa!sD2!69c+[O!63C%FbO2SFcQ1NQ1XO1SF!zX$e!s}3eO2SFf!,N~$Fg!sD3kO2SFh!,N{$Fi!sD3vO2SFj!,Nx-Fk!sJ3zO2SFl!,Nu$Fm!sA/4!wV$n!,No$FoO2SFpO2SFqO2SFrO2SFsO2SFtO2SFuO2SF!t=$wO2SFxO2SFy!t9244O2SFz!,OF$F{!sD3:O2SF|!,OC$F}!sA0AO2SF~!,O=$G0O2SG1O2SG2!xu$YQFx!}}&!yP%b!62L$1=!sj%f0!xz$!}N&G3p+05aQFXf8Q3GQ5j!#ph$Q3GQ8>Q2e!wq-I!wq'G4!sB32k!sB&!s?&FbQ5mQ2e!w'$G5O3O3SG6!$T#%6!tv$[QFw!tv3P!tv2T!tv,7p+05]QFZf8Q3P!tv-PQ!t#2]QFv!t#3V!t#2W!t#,8p+05YQF\f8Q3V!t#-V!t#3_QFu!t#3Z!t#2^!t#,9p+05UQF^f8Q3Z!t#-Z!t#3aQFt!t#3`!t#2c!t#,:p+05QQF`f8Q3`!t#-`!t#3eQFsg03h@SG;Q1=QFc!#=x/b!#=x~!#=xZ`!#=x4`!#W@S`!#=u'`!#=u'`!#=u-`!#=u,g03h^SG<QE9QFb!v]$1QFdf<QFbO1SG=Q5j!v\$dO2SG>O6QFe!#;o&d!wk/Fd!wk'QG>Q1FfA!sv$f0O6SG?i3}2A!%3>$}!wd$gQFr!xe3e!xe2h!xe,@p+05MQFff8Q3e!xe-e!xe3iQFq!t#3k!t#2t!t#,Ap+05IQFhf8Q3k!t#-k!t#3kQFp!t#3v!t#1!#6[+!t,'Bp+05EQFjf8Q3v!t,-v!t,3mQFo!t,3z!u-2}!t#,Cp+05AQFlf8Q3z!t#-z!t#/!sv141!sv143!sv,Dp+05=QFnf8Q41!sv,41!sv-O4!s$5!u3${QG1!t;34!t;27!t;,Ep+059QFzf8Q44!t;-4!v43}QG0!t#3:!t#2?!t#,Fp+055QF|f8Q4:!t#-:!v4>A!sv2C!sv,Gp+054QF~f8Q4A!sv-A!v44QFTe!#@U$f:f1g03ibSGHf1QG6Q2gQ61f0O5O2i3~2Hr!t-$~pB0120O4SG!&vb$!#Ub$FSO2ei403HmspB21!/%H$3Bi414__rc!s:$1pB0140i424Hinv!s4$!$2|$2n211100001012!$3'%!t>$Bi433Hf!tK$43!sSE42HR!sR$4!sRC!u?$1!sL'0!sL-122000i451e!u-$5i465Hacc!uQ%6i474Hac!uK%7i484Hsok!s4$8i493Hfb!s3$9i4:3Hv!s3%:i4;5Hpin!sk%;i4<4Hsc!vF$4<i4=3Hs!sx%=!tn$C!tn$c!u<A2c!sR$D!ubBD!s+$G!sLBG!s+$H!sLBHi4>3H!+/6$4>!v]7!sS,4>!sY$I!sLA3I!uA$b!sLA2!#K_$J!srBJ!s+$M!sLBM!s+$N!sLBNi4?2H7!u@$?!u`B?!sX$O!sxB!/UZ$a!u`B!&;U$P!srB!%sC$R!sLB!{s$3S!sLBS!s+$T!sLB!%LI$`!y7A2!&=i$U!sL?213U!#a{;!1$r7Q60O!1$sD!1$B-ei4@2A!wc%@!%Ea$LQ6`O1Q6aQ!0ruF!0r[0`p!0r[-!0r&-f!0r#K!0qe0!sx$!0T]'!0q4-f!0q1K!0po0!sx$!0Sg'!0p>-f!0p;K!0oy0!sx$!0oy'!0oH-f!0oEK!0o'0!sx$!0o''!0nR-f!0nOK!0n50!sx$!0n5'!0m\-f!0mYK!0m?0!sx$!0m?'!0lf-f!0lcK!0lI0!sx$!0lI'!0kp-f!0kmK!0kS0!sx$!0kS'!0jz-f!0jwK!0j]0!sx$!0j]'!0j+-f!0j%K!0ig0!sx$!0ig'!0i6-f!0i3K!0hq0!sx$!0hq'!0h@-f!0h=K!0g{0!sx$!0g{'!0gJ-f!0gGK!0g,0!sx$!0g,'!0fT-f!0fQK!0f70`p!0f7-!0e^-f!0e[K!0eA0!sx$!0eA'!0dh-f!0deK!0dK0!sx$!#5v'!0cr-f!0coK!0cU0!sx$!#5v'!0b|-!0byL!0b_0!sx$!#5v'!0b-6!-OR,!0ZQ%!-0P,!-0b'!-0t'!-1-'!0X+3!0Wc-60Q8xQ!0WA/G!$Tz+3SGKO3SGLO3SGMO3SGNO3SGOO3SGPO3SGQO3SGRQ!0CK1GQQ!0CF=Q!0CA'9{Q9|Q:1Q!0BJ&!':s~!':s~!':s~!':s~!':s~!':s75cQ<0Q<4Q!/rIU!-z%,!%:?;!%N[1!%NB+!%Lv-!$bc%!%NB5!%N7+!/o3-!%N-'!%N+C!%Or'JO3SGS!%Nr,TO3SGT!sk+Q!%N2BBI!,P--!/nq?6Q@6O4!sU06!sO:<`O4SGU!&eS+a!s]/!%MOH!/kZCQ!/i\D!'<yE!/igU!%Ln%7O2SGV!/ir2GW!tAD!/hGZ!/gr<<|Q=wO7SGX!&z>[!%I,EGV!%Fc&GYQ=xO7SG!%Kt+!/e}-!%Dlf!%DRC!%DI'!'?j'Bf6O2f4!%Bh0==!,7E$3qO2SG[!%Bi-5Q1sQ=;f!x7$\O!%Bb04!%Bb$!/ez&!s<&7!%Bx'@CQ!%B~'7!'@e,!38F$!,N4,!sG%34O2SG!0JF%G]!&M`%!#un'!s+G!%BdG!%BR/!#hZ'7!-&q$G^!-K:$!/ej1QG^p!/em22Yp!/er'p+07ZO!%6x$!%7>$!'AcY!-LN%!'Ae~!'Ae~!'Ae~!'Ae~!'Ae~!'Ae1!-]/%=HeQ=LeQ!/Ya2GPQ!/B11GOQ!/AS1GNQ!/0=1GMQ!-n@1GL!-n@2GKQ!-]4-!#E2+Q>EQ5TQ>G!}x%Q?!0Ic-Q>F!s=&!-\\'?1O!-\\,!sM'HQ=I!+@Aw!&^N5K!tX&!#sO'!&=:$G_O2SG`!tj&QQ1RQG`O2QB>!s4&!u9+F7!&ZI'!#3I-!'Bf5!-\o&F>!t6%!-c_~!-c_E!s8$VO2!-T4$F!+GW~!+GW2!#9]+!'d_B9p!#@JD!%\|@=!%[x0Ga!#@3YGaO6SGb!#>/|!,f2'SGc!+[L1^!#=|K!#=^3>K!#<;%1!#<Q1BNf5!#;@?!'86,6Q1VQ>B!-_&%BfC!&x<&6TO!tX%!{+~!{+5i4A1!s[$4ApB014AQ4LQ>EO1e!s/$MO1!-_32GJO4eQ!-^{6Q!-^v9GRO3O4SGdeQGdQ!-^q$!-^a'GJQ>TO3SGe!-]Y5GeO4SGfeQGfQ!-E['?FQ?lQ!-6f-!,{|7!,v]~!,v]I!%aZ;!#M62!#N;'!,^J'J!,^J:!&CH=@5!,0p/Gg!%t?'@ff7!#L5-!'336`!#LJF!#JCD@N!sHD!,\YC!,\:[<y!,IT^GYQ!,I9/!,$Il!s+$e!#3\/B!'02E!yjP!#Jr'!#4I-SGh!'/p4!#Is%!87[%f6O2!#Iz/O!$e$%!+uW$7O2f!2jp%@x!,q8$PQ;hfA!s0+CO2Q!+~Sv!'0XNf0QA6!,qAOA5!$5t+!$5n'!$6=&p+01Tp!,\D6!'HP%!+}o+!#6d$!#7Z~!#7Z3!,qN7!,lf~!,lfO!z_9!-+>9@4f2QGg!#4@$c!#4-E!#>sZ!'=x~!'=xH@9Q?yO!,;XM!sn;;!-$xG!sd;<!,XN_RQ!,X3]GcQ!,Wp9!#YnoB!'?dQ!{1S>L!#6],i!'?T>!#6g15!#6g'SGj!,X70!#6n+6!,X-+;h!,X-&@C!8?M&@CfDO2SGk!t&$Xf!1-x$f7!,6f,SGl!#73n2!/JB\!#79/!,lLJA5!#76,{!#76I!#70~!#70D!,lY0!,ij~!,ijU!#76O!#D>&!#7;+!#7M&!'P@/!#7M~!#7M~!#7ME!,OsWZ!'Mg5!#6aZ[!#6a^@<!#6a0!#8,Th!#8,_i!#8,~!#8,XB!,Hl+!|:Z!#83@!'Pa+QGjf>!#7|-!#8$,!,2d&6O2!#7{&;hfBO2QGk!#7~%FO2Q!#7a~!#7aL!s+$!,G7%!#7m/!,iPS!#H46!#7s0K!#H'7O!#6q$!#7s~!#7s:QQ?gQ!,am~!,amu!&MhH!#Vm&DO!#}-3!#~<-!,as]4Q@f!,as59QDR!#Vu/DS!#|P'@5!0kk2!#W&d!#8]~!#8]F!,aRo!,a7<!,`t<@l!s@<kQ@q!#:I2!#:OH!,_:[@pQ!,[rF!,]u[@tQ@!'z>`!,\z8HO6!#\:^!s|:I!s|0!#\R0O!&ETm!s+$!&EL0!#<%^B013g!s+$hi4B5__p15pB014B!#4Uk!#]B$!'f&:!,]h1fBQ1Pf!$$Z,1f7!#]]&D!#<s2!#<y&!sO$9f:O2!&DO$!&F-&;O2SGmfGO2QGmQ1PQDd!,]h$!s0$L!s0+N!sk&Xf:O2SGnQGnQ1Vf:Q!-POM!#=h_!&EB<pB!,^3hpB114B!#>4/!,^9[!#_J7!$m}'!#>F0!,^A8!#_U3R!{s$!#>V~!#>V6!,8M3!,0#%Q!,+E%!+qR&QAwQB9Q!+^a1BGQ!+^C~!+^C7!|y0!#xh8!s+%BI!#OA-f1QBR!#<qD!+\rD!#=;[<yQ=u!#6u^!+3q/!+]z$O!'ty\!vh2BL!+2K+GiQBnQBoQ!+1sS!$4Y/FA!#xZ$!+^2%FA!+^5&1!%Zw$p+06W!+Np/!'d5~!'d5-!+^?~!+^?~!+^?~!+^?~!+^?~!+^?z!#=i2!-ZD;NQ!$Hl7SGo!#4E:!#zj/p!+A^<!s<3a!+-^T!#4::oQ=vO7SGq!#4=Cw!#5g|~Q!$F\F!$Eh,!+'D&O!+A5b!#D^-!x_;!#Az'3!$EY$SGrQ!1']0BUf5O2SGs!$9L'!#z3&!1&z&==!-l4$QQ1sf5!+Ie,Gt!#Am]!#AO5!$DK1d!$9V$u!$DK&Q1rQ!+^v,QGup!+^y02^p+078!$E/$!#7#$!$DF_!s+$!+_'~!+_'~!+_'~!+_'~!+_'~!+_'8BZeQB[eQ!+]L3!+Rs1BeQ!+R?~QBgQ!+Qd<!#N[5!#Df><c!'ON7!#7-&5Q!-=7H!+PcD!#67[@t!+PGG!#E^=w!#6uPl!#Tsf2!+nDB!#6u%!$Sh&4!+Q>$Gv!+Q>-GhQ!-R>$!05+%@Ef9O2SGw!s3&;O2Q@!2>`'sf6!$TU%x!#Q|K!#QdA2!+n`21VQFF!#Fg&!+Qa3FF!#P-+!+Qd%1Wp!+Qi++06X!#Og%!#Fo$!$Hx~!$Hx9!':LN!+O?~!+O?~!+O?~!+O?~!+O?~!+O?4QB}Q!+Nn~!~P6!#GL3!#G7=@7!#Ga-!#jpG!#F^C!+MdD!#F^^!s@:!#~K~!#~K}!#ll;C1Q@\!#k@V!#X;<!#~'/!#InwB!#|Q~2:Q!#JM,QGvQ!#JD5!-F%L!#J`'!+NM+A!#g/8PQ==fCO2Q!#K$r!s+$!#|MP!#KX-l!#KX$y!#KX%!+O1?!+N|2QGy!+O#12fp+07@p+07g!-fw/!#KW?3i!s+$j!s+$k!s+$l!s+$!+NR_!sh$n!s+$o!s+$p!s+$!1Ey$r!s+$s!sJ-!+M{~!+M{~!+M{~!+M{~!+M{^C4eQC5eQ!+LD&!+?g+Q!+>Z+!'-r%EQCNQ!'}ENCkfC!'Y^&!#AcKCnQCpQCqQCrQCsQCtQCuQCvQCwQ!'y+~!'y+~!'y+z!#w:8!/T4;!%'=-!s/%[!'x|Xaf6QGU!'x|G!'Pg26!'Q$&6!$?:N!#?K<!'xDF!'vt[D0Q=x!t-E!'u8,!t-;!%'7\4O2SGz!%'71!uFZ!%%eF!1H|'=!/SW-!'uq+O!$=ft!{2>1Pf6Q!%%7/Q4HQ=>!'D&,!%%;,Gw!#cE+7Q1sQD3f8!'E?36!$l01!%%,'GxQGx!#cR&QGx!'E70Gx!'E7%7!-^Z$!'E7W!$=QU!#?L1C!#?L${!#?L$D4Q!'vN+QG{!'vQ-p+02=p+07>!%%=/!'v[~!'v[~!'v[~!'v[\!'u}=!'nPYD9QD;QD<QD=QD>QD?QD@QDAQDBQ!'kI[DDQDFQDGQDHQDIQDJQDKQDLQDMQ!'hr~!'hr~!'hr~!#4<:!#<T=!%@k'!$B?4GS!#<T3!'i]AMO2O3!$B}5BPO!%B;:!s`&NO2!#>53!t'+YO3Q!21L&O!21N>!#=`7!'ho<:O2f:!#>H,:!/#,$4!sg2:Q!-~{$!#>j;!s635!'iE%!#?'3!s_5!$E:$!#?1F!'gG\{Q!'fgF!'eBD!'ctD!'be[D\!/i~G!'a4D!#@?V@Q!#@4Q!'al,!u]Q@R!$i}0!'`U4O!$B'si4C5__x!11H$4C!#@UP!s%/!%CI'5!%CI+:!-vo$!%CI,f;Q!'_l0!'`e$7!'`e5Da!'_o2Dd!$@$$!'aQ2!'_/$!'`X%Dc!'_k0PQGmf@!%DY-;!sM$ef=!#Ay3:!%DV7=!'`P/Rf<O2fE!$BI+sf!2/R%G|Q1sf;!s3&}!#BP+}!#BP1|!#BP%<f:O!'`af!#BhS!$BQ44C!#C$CK!#C$$~!#C$%hQ!'a#7QG~!'a&92Ep+06Sp+07F!$iO-!'a4~!'a4~!'a4~!'a4~!'a41!'`V-!'W_+Q!'W;%!'W$&!'/#28!'VvB60Q5!'Vv&SH0!#=2$SH1QDwQ!'Ro+H2dQH2Q!'Rj3!sN%!'Rj0!'PV$!'O|5Q!'Ow%_O1SH3QE9!&LF&QE;QE?QE@Q!'<D,EDO9SH4QGe!#Z}&jQ!':B3!sF$O4SH5O!':B%Q!':=1!tp%!'9y/H5!'9y$Q!'628!'2f6!sl'!'2f6QEUQESQEVQH4O1SH6!'2\7QEXQEYQH!%-p%hO3SH7Q!'2-3Q!'2%0H4!&OP1!'1g7QE_!tJ&8!&i&'!'1]$QEb!s@&9!'1XIEdQ!u80H7Q!'-;B!ts5!',y7!tk-!',y%!tc:!%js;!',_0`p!',_-!',--!','-Ej!uF5!'%cA!uF5!'%I7!uF-!'%I%!uF4!tR'nQH6!&~C,H7Q!&}xB!tR5!&}^7!tR-!&}^%!tR2!vj=s!vj4!&}D'E!%t;0EUQEwQH6!&y_,H7Q!&y??Ez!u86!&uw7!u8-!&uw%!u83!t@,!&uW>E~!t@5!&r78!t@-!&r7%!t@0!vP<F!%s}4!&qu'!&qA-f0!t~&!&q#?F8!t~6!&m\7!t~,!&m\&!t~1!&m\0F:!s~6!&jH7!s~-!&jH%!s~-!u|=<!u|4!&j-'!&iU<F?!td6!&f24FB!td/!&c%%!td0!sf/!&bg2_O1SH!uA$!&bg'H;!&bgJFGQH3!&H]$!&_I7!&_//!t4%!&_/6H;!&_//`QH!2e9&2_O!&_/1`!&_/'H:!&_//Q!&T0%!&_+$_!&_+,_!&_+$H!sY$3!&B9%H:Q!&^2$`!&^23!&]p0!wt$!9rQ'!&]k:!&]Q0!sZ$!&]Q'!&\x,H=!&\xB!sa$!&\x'FWf0Q!&BY/H=O!#Av$!&BR&p!&BJ,p!&BBGp!&B;Gp!&B5g!tl$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<p!&AI~!&AIip!&AB~!&AB~!&ABMp!&A<~!&A<~!&A<~!&A<~!&A<6!6l]$!&A<Np!&A6'n10213|1200102111451112P!tW$!#PI$0!t]=!4HI6Q60Q!4H'G!4GR-ei4D2Ll!tf$D!'Zv$!4J9,2O1O2!&C$J!t`&p+05!3s_%5!&5&$!tz/b!s=,!&mK?5!3s\7!#<x/!&Cm1!47&$!&C/0!45N$!&BI0!43r$!&Ac0!42>$!&@}0!40b$!&@?0!4/-$!&?Y0!4,R$!&>s0!4'v$!&>50!4&B$!&=O0!4$f$!&<i0!4#2$!&<'0!3}V$!&;E0!3{z$!&:_0!3zF$!&9y0!3xj$!&9;0!3w6$!&8U083!&7o4!3s~$!&71-!%bX&A!&d1%B!&d1~!&d1Z@!&d14@!&d1S@!&d1'@!&d1'@!&d1-@!&{$-H>O3SH?!&9W&FQ8IQ8lO4SH@!%sF'!%nC~!%nC1Q2!,QmV!$%q@!0sV1!#gN&!s[Av!0aH/!#gfB!wy$QQ6Vf0O2Q1VQ8Hf!,@z-!3]U-S!${7$QO!%sq~!%sq9Q1VQ9wQH>Q8I!3[:$H>!15o$!1WV-AQH>QH@O4eQ!1Kl$H?!&bs$P!sG/!%k<$!y=,O3SHAO4SHBeQHBQ!1KW1B!}-&C!}-~!}-\A!}-5A!}-TA!}-+A!}-+A!}-/A!}-0CO3QHA!%ni0BQHCQ!vc%DeQHDQ!1M?1D!&}l$HE!1M?7D!&}l$HF!&}l$HG!sG6VO2SHH!&}o$HI!sG6ZO2SHJ!&}r$HK!sG6`O2SHL!&}u$HM!sG6eO2SHN!&}?$HO!sG6kO2SHP!&}B$HQ!sG6vO2SHR!&}E-HS!sM6zO2SHT!&}H$HU!sG541O2SHV!&}N$HW!sG64O2SHX!&|w$HY!sG6:O2SHZ!&|z$H[!sG6AO2SH\!&}$$H]!sG5>qO2SH^Q!1M1'B!xs$3SH_!-sT$H!vn$aO2SHbO2SHcO2SHdO2SH!vf$fO2SHgO2SHhO2SHiO2SHjO2SHk!1M1$CQ>WQHGQHkp!1L{&HIQHjp!1L{&HKQHip!1L{&HMQHhp!1L{&HOQHg!1L{'HQQHf!1L{'HSQHe!1L{'HUQHd!1L{'HWQHc!1L{'HYQHb!1L{'H[QHap+04W!s4$]QH`p+04V!s4$_!1M1%>!1M1KHE!&zW/D!#3D~!#3DZB!#3D4B!#3DSB!#3D'B!#3D'B!#3D-B!#3D/lQ!1Lv4HF!vJ&HlQ!1Lf4HH!sD,!1Lf4HJ!sb-!1LV3HL!sD-6!sD4N!sD-!1L63HP!sD-!1Kn3!~E$!td'!1Kn3HT!sb-!1K^3HV!sD-!1KN3HX!sD-!1K;3HZ!sD-!1K'3H\!sD-!1Js3!~,%!u&&!1JsIHmeQHmeQ??QHl!{0%?BO3SHneQHnQ!&#s$1PQ!1El$!1EP$!1E4$!1Dp$!1DT$!1D7$!1CS$!1Bo7CO1O2SHoQ!1Bo'C!1Bo&HpO2SHq!s[1!zn'!$>F$HrO2SHsQ1VQHr!/RA$HtO2SHu!#4Z%vO2SHwO2SHxO2SHyO2SHzO2SH{O2SH|O2SH}O2SH~O2Q!1Bl~!1BlM!0=1~!0=1~!0=1KQ?oQ!1?X1!0;%~!0;%=!{+$IQH~!s/$!1?U~!1?U6Q?vQ!1<n2O!xk~!xk~!xkO{Q!12qSj!12q~!12q<!y+$KQH}Q!12n~!12n:Q?~Q!10@6M!y9~!y9~!y9N@BQ!0xmqjp!%M}&!%Mx%!0xm~!0xmNH|Q!&-E~!&-E=Q@TQ!0gkn!w%6!0gk~!0gkFH{Q!%z8~!%z8=Q@^Q!0W}t!w%$G!{+3!0W}~!0W}CHzQ!0W}~!0W}RJ!#5r~!#5r~!#5rLaQ!0Uz6J!#Aw~!#AwASQHyQ!%s0-H!v0~!v06wQ!0?S~!0?S&!}3$Dp+06Ep+06F!#9C9!0?S~!0?SBHx!s/$!0?S~!0?S6Q@|Q!0<}7H!}D~!}DD!up~!up-~Q!09f7H!}E~!}EC[QHw!s/$!09f~!09f6QA1Q!0737G!xv~!xv~!xvN!0,m&!03t2G!xv~!xvBHqQHv!s/$oQHp!#=3~!#=3;1!03t&!/`Y%2!s5,p!-Kg~!-KgF!y,~!y,5!#^/-!5ia%!v#~!v#I!y<&u!-T1%HsQHt!y<~!y<>VQG!1|;$QG_p+!1[Y~!1[Y=!uqI!u_/!u}5!y-M7Q!01e,G_!uq~!uqF!01e/!#o=5!#eR&!01]'E!#o:~!#o:ZC!s6+Hr!#o-OC!#o-'C!#o-'C!#o--C!#o--I0!01Z$I!}|$VQI1!0-l9I0!01Z$I2!sO&2!sO>dO2SI3!sO&3!sO>eO2SI4!sO&4!sO>fO2SI!1?N$QI5!sO>gO2SI6!sO&6!sO>hO2SI!4[4%I7!sO>iO2SI8!sO&8!01Z9I0!01Z$I!2b|%I9!0119I0!01Z$I!,lc%I:!sO>~O2SI;!sO&;!01ZCI<eQI<eQAIQI0QAOO2SI=eQI=Q!0-':!3\{:=J!0,t&I!07:%I>!0&p0I?Q1P!s{U!0,l,I!07B%I@!0+o0IA!t$X!0,l$I!07E%IB!s{2C!s{X!0,l$I!07H%ID!uz2E!#qM$IFO2SIGO2Q!0&I$!s~+f!0&P;!sI0SI!4@b$QIH!0&W1I!0eG$IAQIGQ!0+S%K!t'Ba!sI1SII!t'&I!0+S1IA!t'%CQIFQ!0,X-E!0,XD!t'+J!t'&J!t'3C!t'%E!0,X+=J!v-=!sB%SIK!su&K!v#3E!0,X=QAeQ=K!0&Y&IL!sj&L!0&YB=K!0&Y/IM!s_&M!0%}B=K!0&Y&IN!sZ&N!sZG!0&Y$IO!sZ&O!0&Y;IPeQIPeQAlQ8CQAoO2SIQeQIQQ1LQC!2[j-QC=O4SIReQIR!,Gu&!-`1?!-K3DM!#;V%Dy!#9Q1K!|8+K!|8+K!#9Q-K!#9Q,f1O!-]p/!-]f6!-]a<O2!+|X+?2QCJO3SISeQISQ5jQDqQC!z7$!$qZ6H0!,%x8A;O2QC=O5O7!sv&TdQIT!$q<50!$q<,=p!-eE$mQ8@QAn!$q</I!$q<%!,B,K!,A}'!,Au'!,Am'!,Ae'!,A]'!,AU48I!t6,8MO1Q!,>L=IU!$rm1!$rg'!$rr,CO9SIVQHA!y$'!$rr5!sF$O4SIWO!$rr:!w7;m!w7&SIX!$s6,IW!$s6<CJ!,&B/Aff!3%Y%3{!$sL5!tF$IX!$sL:AfQEVQIVO1SIY!$sL>I!#<o$2hO3SI!+r63!;sV5Q!$gK-JQAfQIV!+D2<K!yE&!;uh3!$-C$AfQE_!tu&[O!$f+%Af!sX%Eb!s@&\!$swIChQ!uc0!uF5N!uFBK!sj$!uF>!5\K%6K!uF9ChQ!u>,Ch!sP%!u6:!$U%E6!:gj%6L!$U%76!:fxE6!:fxE!v^'!#5Y$N!#5Y&}!#5Y$D~!#GU%]!v|CP!v|BMQI]!v|@N!$}y,!v|6I]!v|-I]!sy&\!$v$9SQIY!$v$,!t}+EoQE[!tt>N!sa$V!${t<!$v3'S!t]-!${l&!t]2QEi!$uM$CCQIY!$uM,!t],xQEk!t]>QQEj!t]6!$y>+!$uX'j!t]/!$y>%!t]3!tK3|QEp!tK>RQEn!tK6!$y7+!$uc'n!tK/!$y7%!tK0QEv!$t}$!tK+F5Q!+vj2Q!$xJ3!tK5!$xJ+!$u0&Ez!tK/!$xJ%!tK1!$x03!s~4!$x0,!$u0&E~!s~/!$x0%!s~-QF4!$tJ-X!|O&Y!#SZ~!#SZZW!s6+>2!#SZOW!#A/'W!#A/'W!#A/-W!#A/,!vu6!$z#+!$wA'8!vu-!$z#&!vu/!sf0!$yg+=!+V4%!6X$&SI^!$w98!sY/!tA&:!+Wq-!$zB%!+Wq'!tF7!#4D,!5fO%6[!#4D0!+Wk&!'yw&!$wb-I^QFJQ!+VX=!$zP,!+V>%!8vr&pB013|!+V68!${x,?!+g$2!$w&;C!#9,3!6ViE6!6Vi?SI_!$wX5!uI-!t7&!8y>-!+UB1!+U9'!8y>5SI`O2!+U6'I`!s/$yQ!+OQ:^!+OQ$!+O;$]!+O;=G4QG5O3SIa!#K3%!+NR9^!+NR$!+N<$Y!+N<7!si2!+N<3^!+N<$!+M~$U!+M~7!si2!+M~3^!+M~$!+Mh$Q!+Mh7!si2!+Mh3^!+Mh$!+MR$M!+MR7!si2eQFsQ!+MM1FBQG<QIU!+JE-QG=Q!+J3&G?pB!+IU<^!+IU$!+I?$I!+I?7!tR2!+I?3^!+I?$!+I%$E!+I%7!si2!+I%3^!+I%$!+He$A!+He7!si2!+He3^!+He$!+HO$=!+HO7!si-!s`141O2Q!+H9$9!+H97!s`,!#f:7!+H97^!+H9$!+G{$5!+G{7!uJ2!+G{3^!+G{$!+Ge$1!+Ge7!uJ=AO2Q!+GO$0!+GO7!uJ3!+GO0QGHf1QIa!+GJ-pB!+GD-O!%'f+I_!%'f~!%'f~!%'f~!%'f~!%'f~!%'f~!%'f~!%'f~!%'f~!%'f~!%'f_!%&/72h!%&/WE2LgpB014Ef0O1n200213|!t_%2!th$!s'$i4F2b!}W%F!tm$|!%&9F!8`y%5!8`yD50O!6nJ75!8`yG5!8`yE5!8`yAei4G3AMS!uZ$Gi4H3AMW!s3$Hi4I3AMP!s3$Ii4J3AMH!s3$Ji4K3AMZ!s3$Ki4L2A!sL%Li4M3AP!vO%Mi4N3AP1!s3$N!s+-M!sR'O2Z!#5;$Oi4P3_H3!wX$Pi4Q2Zs!s2$Q!z8+0!z88Ui4R3_H!uD$4R!sSES3_H!#8V$S!sSET3_H!}{%T!sSEU2_!#5K$!{G,0!{G9i4V2C!vA%V!s+'014U!s+$K!t8C!sL$J!sLH!#6WB!sL%H!sLHG!sL?2!sL'Ui4W3SSZ!s3$W!t#Ci4X3SS!vT%X!sSEY3SSP!sS$Y!sSEZ3SSW!sS$Z!sSE[3SSS!sS$[!sSE\2T!#>6$\!sRE]3RTC!sS$]!sS=i4^2S!|g%^i4_4Hfl!{6%_i4`4SL19!s4$`!yn=i4a4Hfl!{?%ai4b4SL18!s4$b!y@A4ai4c4SL1!+Yi$c!zz?!sT%d4SL16!s4$d!uwA4ai4e4SL!'-q%e!sTEf4SL!+]}%f!tX+!sT<g4SL!1fr$4g!sTEh4SL!2pH$4h!tXEi4SL!2q,$4i!t&Ej4SL!%oF%j!t&Ek3SL!xA%k!t%El3SL!x8%l!sSEm3SL!x7%m!tUEn3SL!x6%n!sSEo3SL!x5%o!sSEp3SL!x4%p!sSEq3SL!x3%q!sSEr3SL!x2%r!v+Es3SL!x1%s!t$Et3SL!s3%t!sSEu2SL!s2$u!sRB_!sX%!sL+!|d9Ui4v2M!#63$v!sxA3Ui4w2M!#62$w!sREx2M!#61$x!sREy2M!#60$y!sREz2M!#6/$z!sRE{2MF!sR${!sRE|3Hf!%F#$|!sSE}3Hf!#>e$}!sSE~2Hz!sR$~!yP?213Ui503P3!yP$50i513P3!sl$51!x6A3Ui522P!s_%!#PoBUi533P2!}d$53!sSE43P2!}d$54!ubD553P2!}d$55!sSE63P2!}d$56!tUE73P2!}d$57!t$E83P2!vX%8!t$E93P!#;/$59!sSE:3P!#:~$5:!sSE;2P!t#%;!u%E<2P2!sR$<!sR?!y<%=4UIN!|l$5=i5>4UPV!sb%>i5?4UHD!s4%?i5@4UST!t~%@i5A4UST!y<%Ai5B3US!s3%Bi5C3US!sN%C!#~/+!tX$7i5D5ub_S8i5E!s/$1i5F8ub_strm1i5G!s2'8i5H6ub_hd2i5I6ub_pv2i5J6ub_inpn30!z},7115D15E15F15G15H15I15Ji5K2UBpB215Ki5L3AM!s3%Li5M3Kh!}&$5Mi5N3Kw!s3%N!|%EO3Kwr!sS$O!sSEP3Kin!sS$P!sSEQ3Khl!sS$!#JMD5R3Kp!sS%!#JMD5S3Kw!sS%S!x~C!#O~BfEQ2Vf!;sjAf!;sg6f!;sd0SIb!#Ou6f!;sdBf!;sa7SI!+k2,e!u;F!%fZ%U!%fZ,UO2dO3Q1=e!uV;IbQH<Q1=eQFKQ1=e!/q=0!u1,!t[0i5T4Lil!v~$5Ti5U4Lai!s4%Ui5V4Ln!s4&Vi5W3Lhs!s3$Wi5X3Lw!s3%Xi5Y3LIN!s3$Yi5Z5Lstrm!s5$Zi5[3LHD!s3$[i5\3LPV!s3$\i5]2LW!s2$]i5^2LS!s2$^i5_3Lsp!s3$_i5`5Hlook!y6$`i5a3Hai!s3$ai5b3H!#ED$5bi5c2HL!s2$ci5d2HK!s2$di5e3HRI!s3$!&5H$u!ur$Oi5f4reg!|h%fo").
Qed.

End Walk.
End FXG.
