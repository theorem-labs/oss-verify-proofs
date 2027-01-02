(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aB.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aB. *)
(*                            's D6A/FillWinF6aB replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the slide (the twin of               's
   pieces): the loop head (f + 0x144) to the no-slide join (f + 0x370) or to the window copy through __asan_memcpy, the
   field updates, slide_hash's two loops (inlined, each element shadow-checked), and more += wsize. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aB () := KReplay.lz_vm "#%VhC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t-T4D17b3DUA3Tr23D6A:FillWin6aA2RI!u$g!sw&Model5fw_wf00C!v$r9ds_w_size!t$s<ds_hash!t'%!w#q4CSTL!szr6LREGSAC56Stdlib6ZArith6BinInt1Z2le!sB<3add!sC=sub!}I>Z02!wAs;ds_strstartC9!t&T2E1!v6'Mem5fp_sp!w3g6Segs6a8s6a_segs!x/sFW_STK!#3T15Logic3and00!wi=pow!vGd4fp_S!xW@1!t2Y8DSLayout8dsl_SIZE!tzhW!{Q>t!txcp_window!w9=mul!zZhPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zvk5fp_IN!t]b5zp_in!#6se6ZIface7arr_lenI!~Z?!#=Ps8cs_input!t#s7!#94$mC!#@Qq6wf_wsr!xrhwf!tlwhsr!s}s5wf_ni!wis:cs_next!{,i!u#4a!u#t;cs_avail!u$v8wf_inle!v%xws!#?672eq!~0i!t>4l!#IXw!#<z$!~/xz!u#s>!u#+!#K^k!w+3pl!#63vprev!{Cwwmask!y,x_!t$k!w#3hs!s|x!w}xhead!w}wh!w}w!#S\'!x$w9!x$$hif!#?:s=!#Uc'!t+k!#472ins!|1winser!u#t7wf_loo!y4xlooka!{:w5wf_sl!s|wm!x%t>ds_match_!#XS$!u'vih!u's8!z-%_h!#6:ww!~2xigh_wate!#G_wt!#E^wtota!#E^v7wf_wrap!u&s7ds!s~k!#Qg%3arr!#FU9x00I!#N_T4LibA5ExecF7mstepsF00C8!t~UPropExec4mkstK!#mQC!#nf,!u<-4True01!#c9m7s6a_rom!#c8q3FWX!#i<wC!wB`get!#TTZSymEx2Expr2zwC>!uQe;!uQ&F6aB3FXG4Walk6moreof!#s>;4bool00!u:Y9!u:%Tac6reg_inK!t5<list!#u]-!sF81K!tuA2!xpr9am_bounds!#eR<div!#hw?3!#ZCc3zst!#rSrFWSA!}8uL!ubY6MemRel6mapped!sj`9!s7$_ou!vPs2LFC!#ot7notK!#|cB!zVs5slot!#rRr8fl_list1!s~z2!xG`4cell!w/<3na!#3D>!sE$1I!#;#<!$$Dr6SHW_RI!|psSHW!syg8RtCellsA9rt_c!s0$!s}c5AUB218Ck6aStmt<ck_tabs_shz0C;!t&a7ShadowA4!sso3shz!src6StackA8stk!u_%!x]gDeflKitA6a4rwin!#8GtAM!vbd!#rZ$A8amem_rng!swk:HIGHMEM_LO!#;|c9apart_ge!$'=d:fw_regions!#?g<prod!$#|Z!t:-8fp_!u0$C4!#?X%9micromega;ZifyClasses;rew_iff_rev!#:72Peano2l!siC5mkrelI!#63?!$'n<6of_nat!sF34Znat5Nat2Z6inj_ltK!#lc:1!tn69SatDivModCZ_div_nonneg!s,&!t[<>pow_pos!sNC:pow!sJ&!un<:comparison!uu>7!sL%eI!u:5:ZM!w5,!s\$!xw$!$<K=!#F\$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#KwA1!sxA=!sx0C!xo<4findC!#E\;lengthI!#4i@0!$#3d!#4f%!t5'5Lists7ListDef3nth!$/ha?dsl!#t}/!#3`65proj!$8+b;dsl_scalars!sqg!u'%A!sqb9dsl_prev!sohhead!so[!$1u&;z!vFd!sq'9zsl!$0S%!xE76eq_ind!uob=dsl!#lD,!ssa<!y;$!$Cb_!sr+:!y<$!{<%!spg!$$3$!#Djqhide!#cr8or!#MYthidde!#F~g!#^7,K9fwf_fact!znW!#er,3!#Fuf!#KR%9s!s-$_of!udg9CalleeF6a<win_shad_rngK!#7>96Forall02I!z6X6!#`q$8sidecon!#9>[!sn+c_deno!|^Z!#bO+3mkE!#;X;3app!t/c6NoVals!#;|c3fam!ucdF0'K!x,i5!snY!#h|,4expr02!snj3!snj:!snj1!w-j1K!$a|?5Instr;branch_!sX$2!sXT!x:k;!snj<!vZj3!sn`6!#Ty$!#TZZ!}+,=symex_read_l!#Ec88!#@D$_r!#SM<modulo!sF<9mod_small!#QA<div_mo!$^4<=mod_pos!#o2$!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL+!#W/@9and_morph!sOB6eq_iff!w19!#X[$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#YYDappK!#OK?!#Uz/2!#R&C5Psatz06!sOK!sxL4!#Sp=3Pol!#SnE!sp&5!sOK7!v8N1!#Xl?3!sD@2!#XlE8!sJF5!#VhH3!#WZD2!sIE7!t_F7!t_I!#Y;E!u&F5!t_F3!#J>75False!$-E`3rdn!#vgC1!$wB:?!s<26BvBase=bytes_le_to_ZC!#;,b2ed!#I8g!#J6$Sym6sh0_rd!|5N!x6F4!u^d6szwrap!#I`\Aux>!sj%32!#:|$!yrF6!#L1B1!#KA_9scs!#KBh=!t^%_of_rev!#iv73and!#?hd7pins_okI!#B~h0!{gevv!uJc8vb_goal!$E^f;Lmatch!$Om%b_range!s~r2wb!txsp!txzpb!xOd3vf!ztd8f!xP'!{ecrg!so$I!#J,f!#W^`7flat_ok!#Vq<s!#cCZ!tv'sok!t/@fst!$=|{7shS_top!#<MJ>Riscv!sE+8store_ok!x`c>!#N1$!su'!#?S2!#{?%e!#w^4!#z53eC!$FP?;bv_unsigned!#IZA7!#|x%!#OI<to_na!#9Lc8!{T&!#c?a6acc_in!ska<rng_acc_litZ!$E2|shAccS!vWY7!vW%F7accs!z9\!sl'8run_acc!$;{r4fwCA!y0c;entry!%;G$!u]a<!|n$F!#zZ%!#4]^9sym!%=%%1!#\,i4!#86`s!vD$00K!slg1I!v;j!#9m`3ru!%$y>N00!#5=@5bv_eq!#;@`reg!|n]!vu+_reg!#>Odchang!$IyZ!sn-sr_pins!uJ`5sr_i!#>2ainv!vyc4s_pc!sh`9mem!#M/^!v-+_log!#UYU7CatExec6wbytes!#U9RZ_to_le_!sc&!{u?4BvWf!$9f9x0!$LGr7RI_slot!v1^D!$1Q$_!uZ1!tuq:cell_wo!%Dhi!t$5s!t$v!$_a$_via!#k^;tra!~@b6sr_getC3!yj%7tactics<f_equal_help!$@2Bmod!$@21!#4ja:!$^h$_sub".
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
Hypothesis AMEMCPY : asan_memcpy_run6aFk.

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
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_slot := (FillWin6aA.RI_slot mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.

(* the slots and fields a run reads, as rdn facts on m; the shadow facts on m; the disjunctions hidden *)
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
Local Ltac open_fwx HX :=
  let H := fresh "HX" in pose proof HX as H; unfold FillWin6aA.FWX, FillWin6aA.fx_list in H;
  cbn [FillWin6aA.slots] in H; open_slots H.

Definition moreof (s : deflate_state) : Z := 2 * ws - ds_strstart s - ds_lookahead s.

(* the head reads: window_size, lookahead, strstart, w_size, behind their shadow checks; the three loop slots *)
Definition HDRDS : list (option expr) :=
  [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 104)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
   RVal (EAdd (EVar 32) (ELit 104)); RVal (EAdd (EVar 39) (EVar 39));
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 41);
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 42);
   RVal (EVar 39); RVal (EVar 39); RVal (EAdd (EVar 39) (ELit (-262)))].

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
Local Ltac run_h s dirs rds :=
  let pins := eval vm_compute in LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_lookahead s; ds_strstart s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

(*                   (proof only): the state's shadow bytes lie outside the state and below 2^64 (from HAM's band,
   LayoutA.amem_rng: LowMem gives the right disjunct, HighMem the left); fwaF_close3 = these on the two goal shapes the
   z49       found slow, else fwaF_close *)
Lemma shS_out : forall c, 0 <= c <= 5968 ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + 80 \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwaF_close3 :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + 80 \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_out c); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  | _ => fwaF_close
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

Lemma h_noslideA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_strstart s < ws + (ws - 262) ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x394)) : word) m' s6a_rom)
    /\ RI m' s /\ FWX m' /\ LREGSA R /\ getr R 8 = zw (moreof s) /\ getr R 22 = zw ws
    /\ (forall r : reg, reg_in r [8; 10; 11; 12; 13; 14; 15; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hns. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31).
  open_ri HRI.
  cellS Hz dsl_window_size C104. rewrite Vwsz in C104. cellS Hz dsl_lookahead C180. cellS Hz dsl_strstart C172.
  cellS Hz dsl_w_size C80. rewrite Kws in C80. unfold cell in C104, C180, C172, C80.
  clear HROM. fwa_hide.
  Time run_h s [false; false; false; false; true] HDRDS.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        17 accesses, 10 stack-region goals, 19 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
  18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
  14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
  10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one.
  10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
  6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto.
  15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto.
  11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto.
  7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
  Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide.
  lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ ?m' _) |- _ => exists R, m'; split; [exact H|] end.
  assert (Hsp3 : 320 <= sp <= 2 ^ 63) by lia.
  split.
  { repeat (apply RI_slot; [ | exact HK | lia | rewrite length_Z_to_le_bytes; lia]). exact HRI. }
  split.
  { unfold FillWin6aA.FWX, FillWin6aA.fx_list. cbn [FillWin6aA.slots].
    repeat match goal with |- _ /\ _ => split end; try exact I; frame_tower Hsp3. }
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity]|];
    let A8 := fresh "A8" in let A22 := fresh "A22" in
    symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22;
    split; [rewrite A8; unfold moreof; rewrite ?szwrap32_small by lia; f_equal; lia|];
    split; [exact A22 | fr_weak Hfr]
  end.
Qed.

(** the slide branch: to the __asan_memcpy call (window[0 .. n) := window[ws .. ws + n), n = strstart + lookahead -
    ws), returning to f + 0x1d8 *)
Lemma h_slideA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ws + (ws - 262) <= ds_strstart s ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! AddrA.f___asan_memcpy) : word) m' s6a_rom)
    /\ RI m' s /\ FWX m' /\ LREGSC R
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x1e0))
    /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart s + ds_lookahead s - ws)
    /\ getr R 8 = zw (moreof s) /\ getr R 22 = zw ws
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12; 13; 14; 15; 22]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aB ()) [] "#A6up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg003ng005NS1Cp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006`g0088S1D!sQ$O1g009RS1E!s5&f1O3g00:oS1F!s9$f2O2g00<CS1G!t>+f5!sL$=YS1Hg00>5S1IQ!sy/>RS1J!s81oS1K!v;$1!s%$:O1!u]%LO1S1MO!t5%?MS1Nf4O1!s4$@ig00B0S1OQ!sb&!s%/1!s+1!s//!s5+!s8%!wU&PO1S1QO1S1R!tK%!tQ'S!s,%T!s</!s9%U!tG:1Q!sT7V!tu=!s/%S!sZ3!s^%Wg00CDS1X!xEB3HFWO<g00DZS1YQ1HQ1X!sO$O2Q1H!s0$g00E5S1Z!tX'!uq&[!s6$1!s%1!sB&\O1S1]O1S1^O1S1_O1S1`O2S1aO2S1b!wP$ERQ1OQ1UQ1VQ1WQ!txJQ!ts$g00FXS1cp,1SO2S1d!u/$Ip,1Sg00G6S1eO2Q1a!xq&H>!t9Zg00IDS1fQ1cg00I`S1gp,1pO1!v<$Q1IQ!s7'g00JhS1hQ1[!zb,O2S1iO2S1j!tZ$S1k!t]$KE!up]!tX%LLS1l!tX'S1m!t['!s:&Q!tD%n!ux,MR!tAcNYS1o!tA,p!tA'!s:&Q!uq&E!uq-qO2S1r!tS,O_!tScPhS1s!tS,t!tS's!wK+QnS1u!xj/S6!tCcT=S1v!sI$!tD%wQ1f!tD$!s;'g00UBS1xg00VTS1yg00W2S1zg00XKS1{!v1'1S1|O2S1}O2S1~!y%%20!tt$Yc!yL,!vc,!s,$g00[:!u:WS21O4!u?'!#3K-;O1S22O1S23O1S24O1S25!zt026!s[$!t`,!#4242Q24!#3u'27O1S28O1S29O1S2:O2S2;!uP$\A!uP<Q!to23!sH/O2S2<!s@$E!tT1!t0%=O1S2>O2S2?!t5$]XS2@!t8C!x?&^nS2AQ!w^/2B!sk$`IS2C!t}Icg00a_S2D!sn1EO2Q1fQ2EQ1ZQ!#5y%:O1S2FO2S2GO2S2H!t9$c;S2I!t~FIQ2BQ!s}%}!s_$dT!s\7fAf?O4g00ejS2JQ1yQ1DfAO1!xD-3g00fD!sc8Bf@O4Q!s^&xQ!{$$gZS2KfB!#5A$i!sd$i4!sd8CfA!sd'g00jKS2LfC!#43$3g00kj!s\8DfB!tB4m@S2MfD!tB%!u/0nX!sk8EfC!tI,101fEO1Q!#>d-!yn'O2O3g011K!sm8FfD!tZ,EfF!zF03g012a!s^8GfE!u:3147S2NfG!u:%!sk05O!sk8HfF!u:-6hfH!u:&E!u:98E!sm8IfG!z\019_S2OfI!tW%fQ!s2%Q2F!#5n$1;=!sm8JfH!sm1<TS2PfJ!#;9&!s2%Q1N!s9%!sq$=n!sq8KfI!}',1?FS2QfKO1!sY$@!#5F7fLfJ!{^+1NfLO1Q2QfL!zC'2g01B9!s`8MfK!u-1COS2RfM!uu+!s2$Q2G!u&&D!u&9NfL!sm1FDS2SfN!sm+!s2$!sm,G]!sm8OfM!sm1I3S2TfO!sm+!s2$!#3&,;O1S2UO2S2VO2O2Q!#4z8fPfN!vq'Q2AQ1{fPO1!s{$!#4f8fQfO!tW-Q2DQ1{fQ!#4Z$W!tZ&W!uE&Q!#4?8fRfP!#4;+!tC$RO1O1!ss&!#Fv$2!{f%Q1z!s:-!v@$JQ!s{8SfQ!v@1KgQ1{f!#G]$2X!ti&XQ!v-%g01M!uW9TfR!sn1N[S2YfT!zn+!s2$Q1[O2O2fRQ!#KI&UO2Q1Y!}r/Q2KfV!z$'3!sC4M!sC'!tS'!sJ6N!sJ'E!sJ2g01P3S2Z!v>&V!v^$1|!si/2YfVO1Q2Y!t,7D!sB$!tI/!#4['V!v,/O3O2!s$'g01QAS2[Q1>Q1>Q2[Q1B!s%$Yg01Q[S2\Q1Op,3RNGg01RcS2]p,2fxf[g01SdS2^Q1<!#>80!#Lu-1!s84!s;/7O1S2_O1S2`!#>a&a!s/'bO!#Kx62cg01TGS2dO3S2efZg01TcS2fO5Q!th'1Q!tc3!tZ/!s//!s254O1S2gO1S2h!t>%i!tU7!t['jQ!tV%kf0Q2fO5S2l!y}&!#S-T0fYO;!w=%V6S2!sa,f0O3S2n!sA%WIS2o!sA,1O3S2p!xq'=g01X_S2q!uy&5!#Af'!tu%r!x]$Y`S2s!v;1!w`4!wD;tO1S2uO3S2v!tC+Q!t>22!vd&wO1S2x!tI&yO2Q2s!#Lv'O1S2zO3S2{!sm;!wK%|!se&}!se&!#M`+!{M-2O1S2~O3S30!tc<QO1S3!u~&32O2S33!sw$J!#9:%Y!#9:$Y!}s22!|p/!s{48O1S34!s{&5O2S36Q2sg01ZdS37!ss$!se>2hO1S38!se&9!uX&!tI+1S3:O3S3;Q16Q15O1S3<!#3&$\DS3=g01\dS3>f0g01]kS3?Q3<Q2rQ!s/%35!s/&2y!s/'}!sA'2!s8'!u?+1Q1PO1S3@O1S3A!t`&B!sM42Q1\O1S3CO1S3D!sM&E!sM4]O1S3F!sE$!tA'9g01^KS3GQ3<O1S3HO3S3IO3!s$1S3J!z`$^kS3KO3S3L!vW,3f1O2S3MQ2qf]f1O2O3!#]7$i201rpB1120!#5++!s$,i212m'pB0121O2i221R!s3$2O2f0!#8#2X!#8#>Y!#8#EY!#8#8Q!#7z'!y&$!#7z4Y!#7z=Y!#7z:Y!#7z:!u36Z!u3FZ!u3CZ!u39Z!u3>Z!u3;Z!u39Q!#:$6Q!#9{,!#84'_Q2ef^Q!#8H$!#6u^]O;!t2$n!s+$!#6K$!#54${Q1YQ!#3[-!#3;1]!#3;$]!#3;@!~s$Q37!sN$!s@&3;!{}$!{F'!{=%a!{=/!{8=!{2'!{,;Mf\!x[F]!x[C]!x[9]!x[>]!x[;]!x[:!te5^!teC^!te9^!te>^!te;^!te7!z@McQ2efb!z@fa!z@\a!z@%a!z@Ja!z@Be!z@iNf`!x5Ca!x59a!x5>a!x5;a!x58!t?2b!t?9b!t?>b!t?;b!t?5!yLMgQ2eff!yLfe!yL\e!yL%e!yLJe!yLBi!yL_!wg+d!wg9e!wg>e!wg;e!wg6!s{/f!s{>f!s{;f!s{3!xbMkQ2efj!xbfi!xb\i!xb%i!xbJi!xbBm!#30a2Yfh!wK>i!wK;i!wK4!s]/j!s];j!s]1!x$MoQ2efn!x$fm!x$\m!x$%m!x$Jm!x$Bq!#82bDfl!w,;m!w,1g01_K!#nCEp,3HD2p,3PV2p,3HAMO:!w/$dQ!#ZQ%Ip,1S!#Vd0!#U,11!#P@$3NO1S3O!#MV$!#^4$!#Qs&3QO2S3R!#_5,1Q!sU%SO1S3TO2S3UO2S3V!tD'c!#Qf+2S3W!s='jQ!sN%X!s7$m!s='n!s=&Y!s7$p!s='r!s=&Z!s7$t!uH+!#t='!uM03C!t|'[O1S3\O2S3]!sh&^!sb'~!s7&_!ss-I!v<4!s%j2=!vd/!s$5S3`!sC?aO1S3b!tkU1!s%@_!tA=!s$9S3c!s,%dO2!t[:!yd+8O1S3eO1S3f!sm5gO2S3h!{1$O2S3i!$%5&!wY&jO2S3k!|Q%S3l!s,%m!s,%n!s,%oO2O2fkQ!$-T-q!~%&!#Zy,r!~</2qfrQ2r!#XT&g01`dS3p!|#51Q!#]O$!t{%qO2S3r!{X0!$&Z%3sO2S3tO2S3uQ3dO2S3vO1S3w!tD5!#UU-]O1S3xO1S3y!#UU%z!tb'!tW1!sK%{O1S3|O1S3}O2S3~O1S40!#37%!t,4^O1S4!#ZA%42!s}0!{n$43O1S44!#BNRuQ2eft!#7hes!#7h[s!#7h$s!#7hIs!x,$!#7h<w!#7h\!yv-t!xX2u!wQ'[!wI&5!wI,2spg01aAS46!|E32wO1S47!yk$48O1S49O1S4:O1S4;O2O1S4<!t8;KQ2_O1S4=!t@&>!t@%3rO1S4?!s\>`O1S4@!s\&A!s\&dO1S4B!s\=11!t=&CO1S4!#]U%4E!z~9!#3n$!uS%F!|_+4GO2S4HO1S4I!t7=47O1S4J!t/&K!t/?!#3~'3OO1S4L!#3t14MO2S4NO1S4O!t>>FO1S4P!t>&Q!t>&[O1S4R!s\=3!s}$S!s\&T!tt3!x:%UO2S4VO1S4W!vw>2!#e6$4XO1S4Y!sx&Z!sx'Q!#4V54X!uV%!ts$!~;$]Q3tO2S4^!#4<$4!wp$`!tC>RO1S4a!t;&b!t;$p,1S!|b1!tw43@O1S4cO1S4d!sb&e!uq32iO1S4f!z{%g!#4]-!yd1!sr%hO1S4i!sr&j!sr4!sk$k!sr%l!#`3-!s$'!t{0v!#83$!#7,3vQ3zO2Q!#6;0vQ42O2Q!#5iTyQ2efx!#5iew!#5i[w!#5i$w!#5iIw!#5iA{!#5iX!sV%!#FY%!vr$wQ45O2Q!#4b3xQ4>O2Q!#4D3xQ4AO2Q!#3~3xQ4EO2Q!#3,3xQ!~o$!~,4xQ!}o$!}g4xQ!}Q$!}54xQ!|o$!|04xQ!{r?xQ!{T$!{;1xQ!zu$!z\Fy!u{:y!u{:y!u{:y!u{:y!u{:y!u{:y!u{:y!u{@y!u{7y!u{=!sc0z!}W:z!}W7z!}W[}Q2ef|!}Wf{!}W\{!}W%{!}WJ{!}WAp+01@!}Zk{!zE:|!zE:|!zE:|!zE:|!zE:|!zE:|!zE:|!zE@|!zE7|!zEJ}!ua:}!ua:}!ua:}!ua:}!ua:}!ua:}!ua@}!ua7}!ua;!sa0~!|~:~!|~7~!|~Zp+01BQ2ep+01A!}+e!{S$!}/[!sc%1Q2Q!s0&!}5G!sQ'!}8BD!}8j!t=$!z@9!va%!zC8!sA&!zF7!sA&!zI7!sA&!zL7!sA&!zO7!sA&!zR=!sG&!zU4!s>&!zXE!yJ%!u_<B!u_=B!u_=B!u_=B!u_=B!u_CB!u_:B!u_9!se3C!}:9!sA%!}=5!s>%!}@]F!}@&E!}@iD!}@_D!}@+D!}@MD!}@EH!}@nD!zD=E!zD=E!zD=E!zD=E!zD=E!zDCE!zD:E!zDIF!uB=F!uB=F!uB=F!uB=F!uBCF!uB:F!uB7!sc3G!|^=G!|^:G!|^^J!|^&I!|^iH!|^_H!|^+H!|^MH!|^EL!|^nH!z#=I!z#=I!z#=I!z#=I!z#CI!z#:I!z#GJ!t}=J!t}=J!t}=J!t}CJ!t}:J!t}5!sa3K!{|=K!{|:K!{|^N!{|&M!{|iL!{|_L!{|+L!{|ML!{|EP!{|nL!yb=M!yb=M!yb=M!ybCM!yb:M!ybEN!t`=N!t`=N!t`CN!t`:N!t`3!s_3O!{B=O!{B:O!{B^R!{B&Q!{BiP!{B_P!{B+P!{BMP!{BET!{BnP!yE=Q!yE=Q!yECQ!yE:Q!yECR!tC=R!tCCR!tC:R!tC1!s]3S!z`=S!z`:S!z`^V!z`&U!z`iT!z`_T!z`+T!z`MT!z`EX!z`nT!y$=U!y$CU!y$:U!y$AV!s~CV!s~:V!s~/!s[3W!y~=W!y~:W!y~^Z!y~&Y!y~iX!y~_X!y~+X!y~MX!y~E\!y~nX!xcCY!xc:Y!xc?Z!s[:Z!s[,!sY3[!y>=[!y>:[!y>^^!y>&]!y>i\!y>_\!y>+\!y>M\!y>E`!y>n\!x@:]!x@=^!x@=^!x@:^!x@2!s]2_!sx=_!sx:_!sx/!y8Pb!y8&a!y8i`!y8_`!y8+`!y8M`!y8Ed!$Ca_!w&'a!w]=b!w]:b!w]0!s[2c!s[:c!s[,!x8Pf!x8&e!x8id!x8_d!x8+d!x8Md!x8Eh!x8he!w@:f!w@,!t^$!vZV!sm$!t2$!v]$g01a_S4m!%97-p+01g!sx%!ss'+01fO9!sV%bdS4n!t;&!t,/+01g!x@$g01d8S4!$:Q+!tZ%!sF/eKS4!s|$gQ1J!sJ$Q1XO2S4qQ1X!w$%!sF&p,1SQ1e!s:0!$sR,i!s?2l!s?;!%?n'q!s?2s!s?'u!s?$g01fOS4rg01gV!vu3dsO4S4s!w:&!uG$!ss$1=g01hhS4t!wu$A!sG%f0O1g01iAS4uQ1@O1S4vO3O1S4wQ!sP++01if1O1Q!sB%!yO%i231x!yT$3!w|,g!z[$!s$4!}9Pk!}9&j!}9ii!}9_i!}9+i!}9Mi!}9E!$X0\!{m5i!{m4h!{m$Q!{h;j!vo%!{c7!sA'!sm$jQ!{Q4j!{Q6j!{Q;j!{Q;j!{Q;j!{Q4Q4rQ!{3/j!{3'Q!z_2l!z_4!zZ3j!zZ:!vH>k!vH=k!vH/k!vH5k!vH6k!vH;k!vH;k!vH;k!vHDk!vH;m!vHDk!vH7!}zPo!}z&n!}zim!}z_m!}z+m!}zMm!}zD21!}z]!z,:m!z,=n!z,/n!z,5n!z,6n!z,;n!z,;n!z,;n!z,Dn!z,:20!z,Dn!z,8!v#:o!v#/o!v#5o!v#6o!v#;o!v#;o!v#;o!v#Do!v#;1!v#Do!v#5!}+O23!}+%22!}+h21!}+^21!}+'21!}+L!sQ$!}+B5!}+]!yd5!%Rl&!xJ$22!yd422!yd522!yd:22!yd:22!yd:22!ydC22!yd;4!ydC22!yd6!tH+3!ub53!ub63!ub;3!ub;3!ub;3!ubD3!ub;5!ubD3!ub3!|FP7!|F&6!|Fi5!|F_5!|F+5!|FM5!|FE9!|F]!x,$5!yG56!yG66!yG;6!yG;6!yG;6!yGD6!yG;8!yGD6!yG4!tF+7!uM67!uM;7!uM;7!uM;7!uMD7!uM;9!uMD7!uM1!{lP;!{l&:!{li9!{l_9!{l+9!{lM9!{lE=!{lb9!y26:!y2;:!y2;:!y2;:!y2D:!y2;<!y2D:!y22!tD+;!u7;;!u7;;!u7;;!u7D;!u7;=!u7D;!u7/!{AP?!{A&>!{Ai=!{A_=!{A+=!{AM=!{AEA!{Ab=!xt;>!xt;>!xt;>!xtD>!xt;@!xtD>!xt0!tB+?!tt;?!tt;?!ttD?!tt;A!ttD?!tt,!zhPC!zh&B!zhiA!zh_A!zh+A!zhMA!zhEE!zhbA!xY;B!xY;B!xYDB!xY;D!xYDB!xY-!t@+C!tY;C!tYDC!tY;E!tYDC!tY'!z2PG!z2&F!z2iE!z2_E!z2+E!z2ME!z2EI!z2bE!x>;F!x>DF!x>;H!x>DF!x>+!t>+G!t>DG!t>;I!t>DG!t>%!yTPK!yT&J!yTiI!yT_I!yT+I!yTMI!yTEM!yTbI!w{DJ!w{;L!w{D!%zc%!#rv$icS4x!w6%+02Kg01k8!wI&dsO2S4yO3Q!sH2lPS4zp!$1J&!xjOO!xj&N!xjiM!xj_M!xj+M!xjMM!xjEQ!xjZI!w,/MQ!w?3NQ!w:-!x%$mhS4{Q1O!vw%!%50%Q!%5'$!%t$%2S4|g01njS4}Q!s%7g01oIS4~O1O1S50O1S5!s0$2O1S53O1S54O1S55O1S56Q3rO5!zJ$!tE;!%6G+!%uY&57!tW&58Q56!%3?63eO1S59!sT%:!sR%;!t6B!sN$!sP$<!s|1!t=$2S5=!twH!%AI$S5>!st'?!tr8!%5,'!%HQ/O2S5@!v-I1Q19!v-'A!sb'B!u02A!s=%C!sy?!#]N$S5D!tv:4!%H?&5E!sO%F!toI^!uK/G!t'42iO1S5H!sE%I!syB3|!so'JQ56!zq$!vCJ!%JM&!sf'KQ56Q4V!t>C[!sV'L!sV$_!t=H4!%E/+5MO2S5N!ul%!~e,!sU$LO1S5OO2S5P!s}I!%Hg$5!&,E$5RO2S5S!t$$!#3d'!v'H!&M0'S5TO2S5U!tl&!%9t/5QO1S5VO2S5W!%9g$5X!%9g$5Y!t5B4!vS$S5ZO2S5[Q56Q5W!sYC!v&$\O1S5]O2S5^!ta,4V!tM&_!tM&`!sr?!y_'aQ56Q3v!vvIF!y//b!xW$3!s`?49!sQ%c!t3$~!t^@!|:&d!uG+!w#$!uH%e!uH&f!sh@7O1S5gO2S5h!ti$]O5g01ohS5i!#8J6!s$5!#<4OS!#<4%R!#<4hQ!#<4^Q!#<4'QO!#<4K!|+$!#<4@U!#<4Y1!wi,QQ4|Q!#:T6RQ!#:'$!#9]3RQ!#9F$!#953RQ!#8i$!#8?3RQ!#7n$!#7]3RQ!#7K$!#7$3RQ!#6_$!#6F3RQ!#6/:RQ!#5a9RQ!#5J9RQ!#4~$!#4d3RQ!#4=@RQ!#3q$!#3G3RQ!#3,9RQ!~h%!~R4RQ!~@:RQ!}w:RQ!}e:RQ!}S%!}<4RQ!}#,Q!|zL!sh/S!xz;S!xz;S!xz;S!xz;S!xz;S!xz;S!xz<S!xz;S!xz;S!xz;S!xzBS!xz;S!xz;S!xz;S!xz;S!xz;S!xz;S!xz;S!xzU!#6tOW!#6t%V!#6thU!#6t^U!#6t'U!#6tLU!#6tDY!#Qn\!wM'U!|_;V!|_;V!|_;V!|_;V!|_;V!|_;V!|_<V!|_;V!|_;V!|_;V!|_BV!|_;V!|_;V!|_;V!|_;V!|_;V!|_;V!|_;V!|_V!sf/W!x_;W!x_;W!x_;W!x_;W!x_;W!x_<W!x_;W!x_;W!x_;W!x_BW!x_;W!x_;W!x_;W!x_;W!x_;W!x_;W!x_;W!x_S!#6>O[!#6>%Z!#6>hY!#6>^Y!#6>'Y!#6>LY!#6>D]!#6>dY!|D;Z!|D;Z!|D;Z!|D;Z!|D;Z!|D<Z!|D;Z!|D;Z!|D;Z!|DBZ!|D;Z!|D;Z!|D;Z!|D;Z!|D;Z!|D;Z!|D;Z!|DT!sd/[!xD;[!xD;[!xD;[!xD;[!xD<[!xD;[!xD;[!xD;[!xDB[!xD;[!xD;[!xD;[!xD;[!xD;[!xD;[!xD;[!xDQ!#5`O_!#5`%^!#5`h]!#5`^]!#5`']!#5`L]!#5`Da!#5`d]!|%;^!|%;^!|%;^!|%;^!|%<^!|%;^!|%;^!|%;^!|%B^!|%;^!|%;^!|%;^!|%;^!|%;^!|%;^!|%;^!|%R!sb/_!x%;_!x%;_!x%;_!x%<_!x%;_!x%;_!x%;_!x%B_!x%;_!x%;_!x%;_!x%;_!x%;_!x%;_!x%;_!x%O!#5&Oc!#5&%b!#5&ha!#5&^a!#5&'a!#5&La!#5&De!#5&da!{f;b!{f;b!{f;b!{f<b!{f;b!{f;b!{f;b!{fBb!{f;b!{f;b!{f;b!{f;b!{f;b!{f;b!{f;b!{fP!s`/c!wf;c!wf;c!wf<c!wf;c!wf;c!wf;c!wfBc!wf;c!wf;c!wf;c!wf;c!wf;c!wf;c!wf;c!wfM!#4LOg!#4L%f!#4Lhe!#4L^e!#4L'e!#4LLe!#4LDi!#4Lde!{K;f!{K;f!{K<f!{K;f!{K;f!{K;f!{KBf!{K;f!{K;f!{K;f!{K;f!{K;f!{K;f!{K;f!{KN!s^/g!wK;g!wK<g!wK;g!wK;g!wK;g!wKBg!wK;g!wK;g!wK;g!wK;g!wK;g!wK;g!wK;g!wKK!#3nO!%+y%2!%+yh2!%+y^2!%+y'2!%+yL2!%+yD2m!#3ndi!{0;j!{0<j!{0;j!{0;j!{0;j!{0Bj!{0;j!{0;j!{0;j!{0;j!{0;j!{0;j!{0;j!{0L!s\/k!w0<k!w0;k!w0;k!w0;k!w0Bk!w0;k!w0;k!w0;k!w0;k!w0;k!w0;k!w0;k!w0I!#38O!%-7%2!%-7h2!%-7^2!%-7'2!%-7L2!%-7D31!#38dm!zm<n!zm;n!zm;n!zm;n!zmBn!zm;n!zm;n!zm;n!zm;n!zm;n!zm;n!zm;n!zmJ!sZ/o!vl;o!vl;o!vl;o!vlBo!vl;o!vl;o!vl;o!vl;o!vl;o!vl;o!vl;o!vlG!~YO3!%/d%3!%/dh3!%/d^3!%/d'31!~YL!sQ$!~YB5!~Yd31!zQ:32!zQ:32!zQ:32!zQA32!zQ:32!zQ:32!zQ:32!zQ:32!zQ:32!zQ:32!zQ:32!zQH!sX/3!vQ;3!vQ;3!vQB3!vQ;3!vQ;3!vQ;3!vQ;3!vQ;3!vQ;3!vQ;3!vQE!}zP!%1@%3!%1@h3!%1@^3!%1@'3!%1@L3!%1@D39!}ze5!z6;6!z6;6!z6B6!z6;6!z6;6!z6;6!z6;6!z6;6!z6;6!z6;6!z6F!sV/7!v6;7!v6B7!v6;7!v6;7!v6;7!v6;7!v6;7!v6;7!v6;7!v6C!}DP!%2p%3!%2ph3!%2p^3!%2p'3!%2pL3!%2pD3=!}De9!ys;:!ysB:!ys;:!ys;:!ys;:!ys;:!ys;:!ys;:!ys;:!ysD!sT/;!usB;!us;;!us;;!us;;!us;;!us;;!us;;!us;;!usA!|fP!%4=%3!%4=h3!%4=^3!%4='3!%4=L3!%4=D3A!|fe=!yXB>!yX;>!yX;>!yX;>!yX;>!yX;>!yX;>!yX;>!yXB!sR/?!uQ;?!uQ;?!uQ;?!uQ;?!uQ;?!uQ;?!uQ;?!uQ?!|%P!%5V%3!%5Vh3!%5V^3!%5V'3!%5VL3!%5VD3E!|%eA!y6;B!y6;B!y6;B!y6;B!y6;B!y6;B!y6;B!y6@!sP/C!u6;C!u6;C!u6;C!u6;C!u6;C!u6;C!u6=!{DP!%6h%3!%6hh3!%6h^3!%6h'3!%6hL3!%6hD3I!{DeE!xs;F!xs;F!xs;F!xs;F!xs;F!xs;F!xs>!sN/G!ts;G!ts;G!ts;G!ts;G!ts;G!ts;!zfP!%7z%3!%7zh3!%7z^3!%7z'3!%7zL3!%7zD3M!zfeI!xX;J!xX;J!xX;J!xX;J!xX;J!xX<!sL/K!tX;K!tX;K!tX;K!tX;K!tX9!z0P!%9@%3!%9@h3!%9@^3!%9@'3!%9@L3!%9@D3Q!z0eM!x=;N!x=;N!x=;N!x=;N!x=:!sJ/O!t=;O!t=;O!t=;O!t=7!yRP!%&^%3!%&^h3!%&^^3!%&^'3!%&^L3!%&^D3U!yReQ!wz;!$}~:3!$}~:3!$}~7!sH0!$x~:3!$x~:3!$x~5!xtP!$x^%3!$x^h3!$x^^3!$x^'3!$x^L3!$x^D3!$x^d3U!w_;!$s~:3!$s~5!sF0!$n~:3!$n~3!x>P!$n^%3!$n^h3!$n^^3!$n^'3!$n^L3!$n^D3!$n^d3Y!wD;!$i~3!sD0!$d~1!w`P!$d^%3!$d^h3!$d^^3!$d^'3!$d^L3!$d^D3!$d^d3]!w%2!wE/_!%?U-3[O1S5jO2S5kQ5!%Bc'H!%@A%l!%@A%m!wpU!$[L%3!$[Lh3!$[L^3!$[L'3!$[LL3!$[LD3!$[LYp!'<:$!wW'aQ!wB%!w+&g020D!vCS!'s6&4HSHW!'s1$p,6HLFimg!wT$!wQ$!uM%@g021Z!t&%!s}2sp!sS$O6Q1Yg022mS5np+03dO1!s8%4DS5o!s805`S5p!u@&dp!%zA%!xY$!s=,!%r=/!sB4l!sB>!%d#,!sB4!%]m,!yq%y!s%$H!+g@+f1O2S5q!'ri$f2!s5%rQ1~O2S5sQ1fQ1cf2O2S5tg026mS5u!t,&if4f3O4!xH+!s++i244len'!x\$4i252P!s2%5!v,%89S5v!v,,2!&T$$4!sC%9IS5w!v053!tX%Q1}O2S5xQ!sJ%e!u>,Q1}!y|'!yt5!}LPh!}L&g!}Lif!}L_f!}L+f!}LMf!}LEj!#6>[!{S%f!{A$Q!{N%g!s3&!z6'g!{I9g!{I>g!{I>g!{I>g!{I;5qQ5sQ5tQ!zm+l!zm;!ze%!z_+Q!zZ+g!zZ0!z1&!&[@2!zJ+h!zJK!vV+h!vV2h!vV9h!vV>h!vV>h!vV>h!vVMm!vVTh!vV7h!vV;i!vVH!}xPl!}x&k!}xij!}x_j!}x+j!}xMj!}xEn!}x]o!tf'!y$/k!z;9k!z;>k!z;>k!z;>k!z;L40!z;Tk!z;7k!z;;l!z;I!u4/l!vG9l!vG>l!vG>l!vG>l!vGM1!vGTl!vG7l!vG;m!vGF!}ZO40!}Z&o!}Zin!}Z_n!}Z+n!}ZMn!}ZD42!}Z]!xq'n!z+9o!z+>o!z+>o!z+>o!z+M4!z+To!z+7o!z+:40!z+G!u2-40!v-=40!v-=40!v-=40!v-M5!v-S40!v-6!u<2!v--1!v-D!}2P4!}2%43!}2h42!}2^42!}2'42!}2L!sQ$!}2B6!}2d42!yk>3!yk>3!yk>3!ykM8!ykT3!yk73!yk;4!ykE!u0/4!uh>4!uh>4!uhM9!uhT4!uh74!uh;5!uhB!|SP8!|S&7!|Si6!|S_6!|S+6!|SM6!|SE:!|Se6!yM>7!yM>7!yMM<!yMT7!yM77!yM;8!yMC!u-/8!uJ>8!uJM=!uJT8!uJ78!uJ;9!uJ@!{oP<!{o&;!{oi:!{o_:!{o+:!{oM:!{oE>!{oe:!y/>;!y/M@!y/T;!y/7;!y/;<!y/A!u+/<!u+MA!u+T<!u+7<!u+;=!u+>!{3P@!{3&?!{3i>!{3_>!{3+>!{3M>!{3EB!{3e>!xiMD!xiT?!xi7?!xi;@!xi>!#lT$g02:]!#l:9O!#hb%<1S5y!#N&&2S5z!tH$y!tC02S5{!s='l!s=0|!s='!~@-2S5}!s='!vJ-2S5~!s='!u-/!|i$1HQ1Ig02=BQ1XO2!tp%2Q3jO2O2S60O2S61O2S6!s5$3O2S64!{EPE!{E&D!{EiC!{E_C!{E+C!{EMC!{EEG!{E]zQ6!z1%{Q6!&MAO4I!vw&H!vwiG!vw_G!vw+G!vwMG!vwEK!vw]!vn$1YQ5|Q6!#77PM!vw&L!vwiK!vw_K!vw+K!vwMK!vwEO!vw]!vn$1YQ5}Q61!vwPQ!vw&P!vwiO!vw_O!vw+O!vwMO!vwES!vw]!vn$1YQ5~Q60!vwPU!vw&T!vwiS!vw_S!vw+S!vwMS!vwEW!vw]~Q60g02>US65g02?`Q!#y#$!v26O6S66Q4~Q4}Q4~O1g02@lS67!#?R%1cQ1cO4S68g02AL!,gg/3g!w4B!,gg%69g02BVS6:g02CAS6;!t>-O2!$#\&!,]5&S6<g02CYS6=g02D>S6>Q1yQ6;g02D]S6?Q1fg02E=S6@Q4~Q1cg02E_S6A!u#%O2S6B!t,'!s}'Q!sD&!t3,CO<g02F9S6D!$3/'6E!+xf%4HO!,qQ$c!s?&F!s4&5lO2!#B?-S6Gg02FjS6HQ1[Q3sO2S6I!uI'[O2S6J!so's!ub+!sz%K!si'L!s/'M!+z5&!s_$N!$0T$GRS6O!t'%f1O3pB0000i262Ha!xb$6S6PQ!sS$Q6F!yD-6S6QQ!te%1`O2S6RQ!tZ+1`!w>,a!uH'S6S!s/'T!sw'!tG$1`!tG,!tA'U!sH&!sv&aO2S6V!tL1WQ6Dp!&PF'6XQ1dQ!vg,e!vg3Y!t{&3TO2S6Z!t{,3T!vW,U!t{,[!s/'\!t{03T!t{5]!t{03UO2S6^!t{1_!tL&2FO2S6`!tL,2F!tL+2G!tL,a!s/'b!tL02F!tL5c!tL02GO2S6d!tL1eQ6D!&V2'6f!zD'VO2S6g!vS-_!vS3h!s_$!+j{%6!t2'4]O2S6j!s_,4^!s_3kQ6DQ!&Xs&6l!t/'WO2S6m!t@-X!s_3n!vG'!vd$o!vG-U!vG,V!vG,p!s/'q!vG1U!vG5r!vG1!ut$s!vG1tQ6DQ3r!u,&u!x@'rO2!u&,3u!u&3vfr!tH$Nf3f0f1O2i271!|L%7S6wQ6NQ!t7$!s5$xf4Q6Ag02H6S6yg02H\S6zQ!}M&O2Q6JeS6{O1S6|Q6pfu!t%&;!t%%!s|'}!s|$d!s|'~f<Q!s[$70Q6afx!s[&@!s[071!s[$^!s[&72fA!s[&3Q6[f{!s[&F!s[14!s[$V!s['5fG!s[&6Q6Sf~!s[&K!s[17!s[$F!s['8fL!s[&9Q6LQ3Gg02I=S7:O1g02IiS7;Q!s3&JIS7<Q1y!s3%gS7=!s3'KES7>g02KiS7?!s;'LTS7@g02M3S7AQ7Ag02MSS7Bg02N3S7CQ1yg02N^S7D!#7f'7Eg02OAS7FQ!s<&!#7^'7GO4g02OhS7HO7g02PHQ!t;&Q7BO2S7Ig02Pjf0f2Q6AQ3=g02Q\S7JO2S7KQ2J!s9%R<f0f2O2Q7JO3dg02Rh!tM%f1O3O4S7Li284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q6<f0i2;7__arith!s<$;i2<7__sat46!s7$<i2=!s7&5!s7$=i2>2z!sT%>i2?!sC&4!s7$?i2@!s7&3!s7$@!sN'A!s=&1!s7$Ai2B!s7&0!s7$B!sN'C!s=%39!s7$Ci2D!s7&8!s7$D!sN'E!s=&!tF%Ei2F!s7&!tF%F!sN'G!s=&2!s7$G!sC-Ei2H!sC&!uP%Hi2I!s7&!ur%Ii2J!s7&7!s7$J!tR-C!u--Ai2K!uE&!t6%K!s+$!us%?!s+$=!s+$<i2L!sO&!sx%LO4Q6:Q6;!#>>'55!#4D%!,~X&K!,];$7MO2S7NQ6=Q!#?F&Q6?Q1fQ6@!#>{4CQ55Q7M!#?+%!sb%OO<Q6EQ6GQ6IQ6MQ6PQ6QQ6RQ6TQ6UQ6WQ6XQ6YQ6ZQ6\Q6]Q6_Q6`Q6bQ6cQ6eQ6fQ6hQ6iQ6kQ6lQ6nQ6oQ6qQ6rQ6tQ6uQ!#4e'wQ6xQ!#3s-}Q6~Q!#3O,71Q72Q!#3',74Q75Q!~_-77Q78Q!~;'!~%$Q!~1&Q!~+&Q!~#&Q7>!|`,@Q!}k$Q7BQ!}a$Q7GQ!}L+!u~%PO4Q7HO7Q7IQ7L!wM$!ys%!z2%:Q7Nf!zT%;!w{%!x/->!xA-@!s8-A!s+$B!s8-!y6%D!s8-E!s+$F!s8-!zM0!s+$H!s+$I!s+$!z+<!s+$!yy<!s+$!yn$;!#GJ,SGS7Qg02SgS7R!#GR$O2S7SQ66O2S7TO2eO7g02TGS7Ug02UNS7VQ7SQ4~Q66Q68O4S7WQ!s:&!z,&!s?&O2Q65Q!#Hd$50Q68Q69!{<'~Q50O2Q6J!zw:~Q1cQ6BQ50Q1[!#Fs&[O2S7X!zm~!zm's!zm3v!zm3y!zm3|!zm2p+01@!zpqE!zp,!v%%Y!zpC6J!zp~!zp~!zp3!yJ$50!#5[+[!}j&Z!yU9!yL%7X!#5D%!#59~!#59'!yJ~!yJ^Y!yJ$!#51DZ!#51~!#51~!#51250Q!#4d%Q7UQ!#4I'50!#4D+g02Uj!'{A14W!#lc'+04Vg02W9S7[g02WTS7\!sTAO8!#m/$X_S7]!#nW%W!sD,4!sD%YjS7^!sD<[3S7_!sD<\<S7`!sD'!#m:'!#WJ%1SQ1{!sU%1O6g02]GS7a!sr,2zp!sG-4!#Yg'+02^O3O9!$^9'4WQ5WQ56Q2L!sT'5g02^PS7bQ1y!s=&WO1Q1y!s[,Y!s[%f0O5i2M1zpB012Mf0Q1ip+04CO6!sR,X!t/&1i!t$%l!vw3Y!vw/XQ7[Q!wC5!sJ1!wC$Q!w>+Y!s?,4!s?$^!s?;_!s?;!w/'Y!w/<XO1O6Q!w&+Y!w&/X!w&3`!w&1YQ3rQ52!#_Q%X!w&&`9!u\3Z!u\/Y!v$9!sJ1!v$2Z!s?,!v$1!s?4_!s?;!v$'Z!v$<Y!v$1Z!v$/Y!v$3a!v$1ZQ4HQ52!#b]%Y!v$&aE!u\3[!u\/Z!v$9!sJ1!v$2[!s?,!v$1!s?4_!s?;!v$'[!v$<Z!v$1[!v$/Z!v$3b!v$1[Q4V!v$$D!sT'5Q!}%%!s8%[!}%2]!sV%f0O5!||,!#f,&p+03^!}'/\!t+,!#fO%5g02bO!vb3]!vb/\!w-9!sJ1!w-2]!s?,!w-1!s?4_!s?;!w-']!w-<\!w-1]!w-/\!w-3d!w-1]Q4]Q5!'mo+!v#$cYS7cg02dmS7!-XH%!+<T'3gO2S7e!s-&f!s_,!#e+$jQ7eO2O2S7gf7O2g02eGS7hQ7gO1Q7cQ!sv%7fp,1S!sY%3R!sY+if9O2Q7hQ7i!sT,!,^y$HQ3]Q3dO!$/l%1!-Q$1!s%G1!s%Q2!'Bk$!s$^S7!+61+O2Q3^!u\%kf<!u\&k!u\0!-X@$r!u\17!+75+O2Q3Z!si%lfA!si&l!si0!-ZF$n!si5l!si,Y!si%mfF!si&m!si/3W!x5&!si4!xV,3X!si%nfK!si&n!tT0d!xE&!si2!xa&3V!sd%ofP!sd&oO1g02f]!#rk$!#n8Ep,2HF!+D|%2h7S7p!#sN&>Q1J!y0O!-?K0!,QR$!s$ES7qQ2>O2O3S7r!}[$!tO&g02i9S7sQ2>O1S7tQ1JQ7sQ7qO1Q7t!sW%u!sW/Q!|X%3S7v!s=/!~;$3QO3S7w!sU0!$1</S7x!sC1!'`G-S7y!sC1!'YX-S7z!sC1!$01&3\O3S7!$0v$x!sF-!$2B5S7|!wG%jKS7}!u-4~!t/$}!u-880!sC1!u-081!sC1!u-082!sC1!u-083!u-'}!u-?84!ur05!-_R$JQ3p!s+$R!#bq+Q3tO2Q5eO2!s:,O3S85!v[1!'E@$!uX'3tO2S86!{d$!t$01j!t$386!t$37!t$7l!t$08!t$6n!t$48!t$39!t$7o!t$0:!t$6r!t$4:!t$3;!s}4s!s}0<!s}53]!s}4<!s}3=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8GO2S8HO2S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2S8O!#4C$7rQ8O!$$&Oj!$$&%i!$$&hh!$$&^h!$$&'hO!$$&K!'O-$!$$&?l!$$&[!vn%1YQ7uQ8N!vwPn!vw&m!vwil!vw_l!vw+l!vwMl!vwD50!vw]!vn$1YQ7vQ8M!vwO52!vw%51!vwh50!vw^50!vw'50!vwL!sQ$!vwB4!vw]!vn$1YQ7wQ8L!vwP6!vw&5!vwi4!vw_4!vw+4!vwM4!vwE8!vw]!vn$1YQ7xQ8K!vwP:!vw&9!vwi8!vw_8!vw+8!vwM8!vwE<!vw]!vn$1YQ7yQ8J!vwP>!vw&=!vwi<!vw_<!vw+<!vwM<!vwE@!vw]!vn$1YQ7zQ8I!vwP!,\-%5!,\-h5!,\-^5!,\-'5!,\-L5!,\-D5D!vw]!vn$1YQ7{Q8H!vwP!,Ue%5!,Ueh5!,Ue^5!,Ue'5!,UeL5!,UeD5H!vw]!vn$1YQ7|Q8G!vwP!,O~%5!,O~h5!,O~^5!,O~'5!,O~L5!,O~D5L!vw]!vn$1YQ7~Q8F!vwP!,Jy%5!,Jyh5!,Jy^5!,Jy'5!,JyL5!,JyD5P!vw]!vn$1YQ80Q8E!vwP!,FV%5!,FVh5!,FV^5!,FV'5!,FVL5!,FVD5T!vw\!vn%1YQ81Q8D!vwP!,Bm%5!,Bmh5!,Bm^5!,Bm'5!,BmL5!,BmD5X!vw]!vn$1YQ82Q8C!vwP!,?f%5!,?fh5!,?f^5!,?f'5!,?fL5!,?fD5\!vw]!vn$1YQ83Q8B!vwP!,=G%5!,=Gh5!,=G^5!,=G'5!,=GL5!,=GD5`!vw]!vn$1YQ84Q8A!vwP!,;-%5!,;-h5!,;-^5!,;-'5!,;-L5!,;-D5!,;-\!vn%1YQ85Q8@!vwP!,9m%5!,9mh5!,9m^5!,9m'5!,9mL5!,9mD5!,9m\!vn%1YQ87Q8?!vwP!#ef%5!#efh5!#ef^5!#ef'5!#efL5!#efD5!#ef\!vn%1YQ89Q8>!vwP!#ef%5!#efh5!#ef^5!#ef'5!#efL5!#efD6!#ef\!vn%1YQ8;Q8=!vwO6!#ef%6!#efh6!#ef^6!#ef'6!#efL6!#efD6!#ef\!vn$g02kfS8Pg02lGS8Qg02mOS8RQ1O!v`$g02nUS8Sp+063g02oYS8TQ1yQ3?Q1!%+s$!s0&2sp!s1%!#wC,!s5%l!s51o!s51s!s51!#y:'!s6&!vE'!s6'E!s61!vq%1!sF,N!s6+GQ1yO1!/4&2!s$%g0306S8U!s0$1=S8VQ2K!s`'2!sj+2M!s0'1z!$1Y$61!wY$4g032BS8WO4S8XO3S8Yg033FS8Zg034NS8[Q!+K^9!s%W56O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dO1S8eO1S8fO1S8gO1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uQ5TQ56g035VS8vg036^S8wQ8vQ8[Q!sO%xg037fS8yQ5VO1O2S8z!$q@$8{Q8y!-[@$8|O2S8}O4S8~Q3?Q8QQ8ZQ8{Q3d!uc$~O1Q8yQ1cO1O4S90!sJ%g038nS91Q3Kg03:6!sI'!sQ/2!su-!tf%x!tD$q!tY$93!tY%94!t8:5!se-uQ5ZQ56Q8zO4S96!s@-xQ5V!s@$!um$!wp5!vK$97O1S98O1S99O1S9:O1S9;O1S9<O1S9=Q9=O2S9>O4S9?!t'&!u50uQ5j!t4'!uA-!%-b$S9@!uA&AQ!vl$9BO4S9C!sf,9A!uZ:D!u@03qQ52!u=,!tk%EO1S9FO1S9GO4S9H!tm:]!tm7U!tm%I!tm&J!tm&KO4S9L!tm-J!tm:M!tm04G!tm,!t`%NO1S9OO4S9P!t\1RQ56Q9=O4S9Q!u#7xQ4UQ52!sI&R!sc1M!uA&9=Q8yQ5OO1S9SO2S9TO4S9U!sv'!z:'hQ9Og03;ZS9VQ2Ug03<bS9WQ2F!sk$>Q9S!#6q$S9XO4S9Y!sg%g03=jS9Zg03?2S9[!vX1\!vX%\!vX&]Q3dQ1!-]S$!+N5$9^O3S9_Q9[!u&&46!+M;$9`O3S9aO2S9b!w%-]!w%:c!x>:g!v`$\O4S9d!sI'Z!t<$!vZ$1KQ5\O1S9eO3S9fQ!t?%g!w%1\!vg$[Q!{e%hO4S9iQ3GQ8QO1O3S9jO3S9kO3S9lO3S9mO3S9nO3S9oO3S9pO3S9qO3S9rO3S9sO3S9tO3S9uO3S9vO3S9wO3S9xO3S9yO3S9zO3S9{O3S9|O3S9}O3S9~O3S:0O3S:1O3S:2g03@8S:3!#:n&!&ac'Q5Yp+02ag03AFS:4Q1yQ5YQ1yQ2J!s2%f0O3pB012!$h=&5YO2g03AdS:5!sR$!-qe$hQ34Q6?!#7K$:6O2S:7O2S:8!sT$BDS:9Q5YQ:8g03BgS::!$x=':;!+cf&yQ3tQ1cO3S:<O1S:=!tT'WQ1I!t1$tQ5XO2Q:5!sd,>!#>7+S:?g03CHS:@!sF,AQ6KQ1!-{i&:>O2Q1fQ:>!sE$O!$xg&:Bg03CoS:C!s`,DQ1f!t`&2S:E!sk$!s7$!sk%HQ:>!sB$!sk,Fg03DVS:G!sk,HQ:<!u='X!uS$!sS'Ig03E<S:J!sS,K!sS,:>Q5W!sS,L!sd$!s=$1yQ::!%+S':MQ!vF+4H!vF-l!vF%!sN+N!vF/OQ:@!sA,P!vA1N!vA&N!vA2QQ:C!s[,RQ!v10N!v1&N!v12SQ:G!s[,T!v+-l!v+0UQ:J!sN,V!v#-NQ4H!sN,W!s_$!s=$!v#$p!%'Y':X!v$+!s;$!v%,e!v%$!sP-Y!v&/ZQ:@!sB-[!v'1Y!v'&Y!v'2\Q:C!s\-]!v+1Y!v+&Y!v+2^Q:G!s\-_!v,-e!v,0`Q:J!sO-a!v--Yp,1S!sP,b!sa$y!t:$!y0$!%#v&:c!y0,3r!v,,3u!y0%!sN+d!v+/eQ:@!sA,f!v'1d!v'&d!v'2gQ:C!s[,h!v&1d!v&&d!v&2iQ:G!s[,j!uX,3u!v%0kQ:J!sN,l!v$-dQ3r!sN,m!s_$!s=$!|1&!%-@%:n!|1-V!y--_!|1&!sN'o!v#/p!|1$!sA'q!v#1o!v#&o!v#2r!|1$!s['s!v#1o!v#&o!v#2t!|1$!s['u!y&-_!v#0v!|1$!sN'w!v#-oQ4V!sN,x!s_$!s=$!v#&!%0`%:y!v#-]!v#,4^!v#&!sN'z!v#/{!v#$!sA'|!v#1z!v#&z!v#2}!v#$!s['~!v#1z!v#&z!v#1;0!v#$!s[&;1!uW,4^!v#/;2!v#$!sN'3!v#-zQ4]!sN,4!s_$!s=$1yf5Q6AQ6yQ!%/d$!t}%Q6KeS;5O1S;6!uL+f0O2S;7Q1ff0!sN&S;8f=Q!sO%9!sO,8O2S;:Q1ff8!sO+;fE!sO&!0%g+f@!vE$f@!sL+=fM!sL&>!sL,H!sL%H!sL+?fU!sL&@!sL,P!sL%P!sL+Af]!sL&B!sL,!/mD$fX!sL+CQ6:!x#,1IfZ!&Je$;DO2S;EQ1fQ;DQ:!uI$FO2S;GQ1YQ!s?+!#=}-34O2S;HO2S;IO2S;JO2S;Kg03EbS;LQ;EQ;F!s+$Jg03FKS;M!s4$EQ6Ap-0Q;EO2O3Q6=Q1!%Bt$fQ1yf!%66$!&BT$yQ1yg03G1S;NQ1ff1f0O2O1i2N1y!sM$N!sS%S;OQ;DQ;D!#@&%;DO2Q:8Q;Ig03GOS;P!t1'!s%/Z!t=0!s19Z!sS&!s~$g03H5S;Q!tg+HXS;RQ1Z!tg&4O2i2O1m!sc$Oi2P1n!s1$PS;S!vT$[Q7XQ:7Q;HQ!ta9h!taFh!ta/Q!t\'Q;RQ1h!tW,!tR%!tM'T!wu%!sZ&!w~%UQ:6Q34g03I<S;V!$vw%!t&&?Q6?!tO:6>!sm&6?f0O!#Y<&3S;WQ56Q34Q;UO<S;XOBOBS;YO<O6S;Z!$wR<!$wL:!$w:-HQ1[Q!z$%[!%=2+;!|7%!s1$I!#3E+\!s/']!%=2/;H!%=23;^!%=2/!{+%_!se%pB1!sI$`p-0!v7,3?Q7:g03IaS;ag03JMS;b!x{%K6S;cQ1yQ53O2S;dQ!s?+_!s-%LHQ1yQ46!$PK&!sT&1O2S;eO3S;f!sY%!s?&!#Kv%O2S;gg03LiS;h!so%MRS;i!x7,j!sW'~O2S;kO3S;l!#Zw'N;S;mO2!u/%Q;a!t105!~p$n!s:'e!sC10O2S;oQ!ss'Q!sn%!$z_$O3O3S;p!$zf&g03NgS;qQ1y!$zq&f1Q!s613!s6&!s+-g03OES;rQ1yf!vS$sf3!sV'O4S;t!s5/f2!s2,O4O4S;u!${}&g03OcS;v!$|&6g03PGS;w!$|F8!%'%@g03PkS;xg03QRS;!xp$59O2S;z!$|r%S;{!skA;zQ7Fg03R5S;|!s|$YQ10Q1!/?z&O3S;}!ss&O7S;~Q4uQ7AO1Q!uE9Q!u\<RX!uYU;}g03S<S<0Q7E!tT'6S<1!tT+!se?g03ScS<2!sp$!|0%\O2S<3!%-V%5VO2S<4O3S<5Q<0Q!sP$g03TFS<6!tM%!s^'3O2S<7O3Q;zO3S<8!tZ'8!v,D!xGXQ;xQ<3!x2'<9!smX!uo%!ud+3QO2S<:O3Q;xQ!xZ/3S!xU$<;!t>+<g03TiS<=!t+7f5O6S<>O7O7!us,!u\]!ts%7!ts'dO2S<?O3S<@!t]+A!u^B@Q7F!uH-<O3S<B!zr+O8S<CO8O8!%,f:i2Q4__x1pB012Qi2R4__x!#9+$Ri2S4__x!#VY$Si2T4__p!sP%T!#6w/!#@_'2O2S<DQ1ff2!#@b&<EQ:<g03UM!#8H%<F!#D7%1If3!zE$!#Fc'!sf%Gf4O2S<!#P^'!t,,!zG$I!s6'If3!xF$Q3UO2f5O!$qy,c!sD&!vo$J!#:#$<J!00b%!tV'K!#9B'!#9H&Q!s+$R!s+$S!s+$Tf0Q3offp,1Sfgf=flp+05oO7S<!vk%;i2U8__sat18!%G@$Ui2V!s8'!%Dz$Vi2W!s8'!%F[$Wi2X!s8'!%F~$Xi2Y!s8'!%FK$Yi2Z!s8'!%FL$Zi2[!s8'!%ES$[i2\!s8'!xE%\i2]!s8'!xQ%]i2^!s8&9!%3@$^i2_!s8'!u&%_i2`!s8'!u&%`O4i2a2H!sX%ai2b2H!tf%bi2c3H1!s_%ci2d3H1!t\%di2e3H2!sg%ei2f3H2!s@%fi2g2r!u`%gi2h2q!s2%hi2i3H3!t3%ii2j3H!zW&ji2k3H!zj&k!sk'l3H2!v&%li2m2r!vl%mi2n2q!s2%ni2o3H2!ty%oi2p3H2!t:%pi2q3H2!sM%q!tr'r3H2!uA%ri2s2r!u3%si2t2q!s2%ti2u3H2!tr%ui2v3H1!tr%vi2w3H1!tr%w!s+$di2x3H1!tr%xi2y2r!t+%yi2z2q!s2%zi2{3H1!tr%{i2|3H1!tr%|i2}3H1!tG%}!s+$ci2~3H1!tM%~i302r!s2$30i312q!s2%1i322H!td$32i332H!tc$33i342H!t\$!%M~%bi352H!s2$!%MK%0i361!v-$36i372H!v@$37i382H!tX$38i392H!u3$!%O=%ai3:1H!s7$:O3O6O8Q2[Q7;!-8\$<MQ<MQ!#xv%?Q<MO1S<Ng03UjS<O!#cg%3Q2sQ5UO1Q56O4g03VjS<PQ<Mf0O2S<Q!->`%yg03WLS<Rf0O1Q5YO3O2i3;2bspB013;O2eQ2[Q!tA/<NQ!t411Ig03XIS<SQ!#xn$4Q!#xi~!#xiY2!#xi12!#xiBQ8UO3Q!#x_'2!#x_'2!#x_'2!#x_-2!#x_$Q8WO4S<TQ8uO2S<UQ5TO2!wM&Q!w>,Q!w9&<SQ<TQ8}O2O3!#Jn$!w;%!#|h+Q8XQ8~O4eQ8PQ8QQ8YQ90Q:1g03YMS<V!sN'!w/%QQ5Wp+024!%Cn~uQ6vp+02P!%Cq1p!,$2$!%Ct/p!+ve$!%Cw/p!+ls$!%Cz22\!%Cz1!#;M%!%D$2!#G\$1O2S<W!%D,'!#A[t7!#>d'XQ!#@>93O6S<YO7S<Z!#@?'<X!#>N<!#>F$!#=z$S<[!#=}&YQ;7!uF%\!#<z%!s3$]!#<'3TS<^f0Q!%'/$1aO2S<_p,1!}+$JO!#6{$;i3<!#9d&5pB213<i3=!s8'!#4J$!%FP%i3>!s>'!#4E$!%Er$`!sD%!s+$^!s+$]!s8-\!s+$[!s8-W!s+$V!s8-U!s8-!sD%X!s+$Y!s+$Z!sh-\!t--!t:%_!s+$!tR$!t^%!t|%3<i3?!t|'!#6r$?S<`!{M~!{M~!{M1!%Rmf<:!%LIB!%q#%QO2!%LQ-3<!w%,!x'%!xs~!xsfp!xg&a!xg'!%uf$KQ3{O1S<b!%YB$!#E|$!s4$!%uk%ZQ1[!s7$S<c!#E{+!%ql%!#X{/<b!#X{2!#Xx/<cO2S<e!#Xx-!z<~!,=W$!z<4U!z<6X!z<6[!z<6^!#6c2!+`B$iQ6NfP!%mj/<fQ6NQ!ub$127fQ!%mg$<gQ<dp-0!#7C9!#79[<Y!#QA^7Q<:O3S<hQ;xQ!#P~'!#7^:4O6S<i!#Pv/!t3Ah!#R83{O1O3!#TZ+!#8?Ei3@4__p!#={$@!v`,1Yf1!#N4+0!#ST%!/yk$f2!#N7$!sA$1!#NO$!{#,!#8h-pB113@f0Q3oQ1d!#8c%5WO!#Eo$;i3A!#6;&7!|R$A!|X%!sD$>p!~h~!~h~!u6&3Ai3B!uT'!#Hi$BS<k!#8i~!#8i~!#8i/!|pB!|?W7!#Xk/!#];$l!#@z'm!sdBlQ7FQ<h!#XR'!{`A!#@m%1Hf0!{C%!#^W$nO2S<oQ1fQ<nQ<j!#V6%12Qf0p,1SO!#O0$!#:?~!#:?~13?O:!#MME!#Is&{O2!%G\$1!#ip'!#JI=!$7&%2O3S<p!#JQ<90!#JQ02Q:0Q6B!sy'SQ8X!sr,S<qQ<qO3!sk42O4eS<r!sn-5Q9~Q!#K<43rp+024Q<`Q<aQ!}3~!}3~!}3~!}3:!#bx%qO2S<sO3S<t!}>+u!soBt!}>a!tB%vO2S<w!}>$v!}>~!}>~!}>n94!}><!|w@5!|w16Q9}Q!$>g-!'q-%!#TG%]Q!$>b%WQ!$>b+W!$>b-!|G~!|G~!|GN!#9WB<0Q!#:/'!{=E!#5#%nQ<nO3!z|~!z|~!z|;!$C+%:8O2Q:9!s1%!$-B%6mQ1f!sC'S<x!#kd$!s<+;IO2S<yO2Q;LQ6mQ<x!s+$yQ;MQ6m!s%$Ap-0Q6m!$,_A;O!zy%!$F9&W!$,5&Q!$$n$!zm~;[Q;]Q;^Q;`!#L|5NQ;_!#K_$S<zQ6|Q;\p!#M0'Nf8!#L80{Q6xf9!#L/%!{Y'!#MH&6~!{E$!{Y$[!sf&E!sf1}Q72fF!sf&~!{q&!#M`'5!{]$!{q$aQ5iQ<fQ78Q<g!#9:E!#M9PX!#KmR1_O1O3S=0!#9N&=1O7S=2!#v]f!}Y,!#D_E!#v3-!#:IG;7Q1HQ<!1@1%=3O2S=4!#t0/1!#D{$=5O2S=6Q1fQ=5!#t3/!~k/p+06OO2S=!#pA$!~s%!#LrE!#3#%_!s8-!#3,4!~I%X!s8-!#Lr~!#Lr9!s+$BO4!#mG+!#;=CUQ5Z!#hkEz!#hk@96!#;G0?Q9|!#;G/!%{0%Q1!1+7/!$i-+S=8p+01J!#;`%1i!#7}+=8!#;`~!#;`~!#;`u!#Nq'7O3S=9Q<0Q!$+{$7Y!s:&:!#;|Q1If0f0O2S=;!1GP$!s3%<!#<7+!wn-1S=!|#%!#<@~!#<@~!#<@%1i!#<@'!s1$!$C\0iO2S=>Q1f!sN'S=?!#<K$!s<+;IO2S=@!#<K$=>Q=?!s+$@Q;M!s/$>!#<K%=>!#<KD1iQ1i!&=-&i!#<K~!#<KM!#<?3<{Q6xQ!#<#D<}Q72Q!#;gO!#^F$!s%2!vO'!$>t+ZbS=AQ;k!$<v,kQ;n!$<J%!$=<5!$=1'oQ;kO3S=B!$<v6=C!#s\+!$<Q,!$<g,rQ1yf2O2S=DO4!$=06sO4O4S=E!#=jZ>!s@<!#cB86O6S=F!s[R7O6S=G!$7R`=!$7G%!#e4C8O6S=!#>&$7O7S=I!$:$wDQ1yQ25O2S=J!#wV0=K!th;9O6S=LO7S=M!$;dy7F!$;d+!tT;:O6S=NO7S=O!$=:|!$>\%PO2!v5+P!t_;;O6S=QO7S=R!#DGe!#9|,!sS?=:!#DG3!s$%!#jjE!10a$S!s+$TpB013@i3C4__p3!s4$Ci3D4__p4!s4$Di3E4__p5!s4$Ei3F4__p6!s4$Fi3G4__p7!s4$G!#4<A1Yf3Q1Yf4Q1Yf5!#k{+2Q=<!$;1&6O!%%a%S=S!sH&!/%X$S=Tf8O2S=U!s=$fQ1cf4O2S=Vf:O2S=!0gV'!s=&Xf<O2S=Y!#:;,hQ1[!sC%Z!#u1$=Z!#Fp2!s+5!$<$7!#mE$!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q<_Q1kQ2;Q3nQ3WQ3VQ1!'rB+p,1S!#>^+p+05Wp+06Ip+06N!#H?$!#=g$!#H<~!#H<~!#H<p!#Gs$xO2S=[Q5V!#HGD9>!#HGA?!#fa29{Q!#f'/CQ9z!#HY/!'}#%Q5mp+02A!#\z&mQ!#\z+m!$t^4m!$s7%m!#W1+mQ:8Q:MQ:OQ:PQ:QQ:RQ:SQ:TQ:UQ:VQ!$m|2XQ:ZQ:[Q:\Q:]Q:^Q:_Q:`Q:aQ!$kE2cQ:eQ:fQ:gQ:hQ:iQ:jQ:kQ:lQ!$hn2nQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ!$f?2;Q:?Q:AQ:BQ:DQ:FQ:HQ:IQ:KQ!$ru2yQ:{Q:|Q:}Q:~Q;0Q;1Q;2Q;3Q!$d:0Q;6Q;8Q;9Q;;Q;<Q;=Q;>Q;?Q;@Q;AQ;BQ!$ae$;GQ;KQ!$Zca!#C3,!#4=/!$VD+Q!$U$+!#9A;!$R~YQ!$R1I!$O;24GO2S=\O3S=]Q<0Q!$QP6!$Ll@!#8?;!uz/<EQ!$Kz04GO2Q!$Kf,!$JhHQ!$JP&p!#3Ei!#|g%a!s+$b!s+$c!s+$d!s+$e!s+$!&mb$g!s+$!&la$i!s+$j!s+$k!sJ-l!s+$m!s+$n!s+$o!s+$!&n:$q!sz-r!s+$s!s+$!&nI$u!s+$v!s+$!$G/%!s+$x!s+$y!s+$z!s+${!s+$|!s+$!$F_%!s+$~pB21!$J#$3!$E?$!$EQ$!$8D$!$F:%!s2$!$F4%!s2$!$6d$!$#U$!#},$!$Eu%!s2$:!#69I5k!#5~<5m!#5v0!#XCIj!#6zEB!#6zAC!#6z0DQ9y!#um54Hp!#um~!#um~!#um~!#umA!#3<$^!#F7'_!#DxA^!#ub`!#4X$`O2S=aQ1fQ=`!#ub~!#ub~!#ublA!#ubXD!{|1HQ9x!#?f-!&ZP,6!,B-'61O1p+01I!#?t%!sE,!#?{'!$NA'!#aD~!#aD~!#aDu7Q<0!#RS+!{YAS=b!vk+f0!vc%1!s>$cf0!v|&QO1!#v0~!#v0~!#v00!yV-!%;_12O1S=dO2S=eO2S=f!#FJ$!sV,=f!#aB/!s?+O2S=gQ1f!sQ0O2S=h!#aP%!sC2!tF/1K!1hE$=iO2S=jO2S=kO2S=l!#au%gQ=h!s+$lQ;M!s/$g!#au&g!#auD!|Y6!#I'%!u3-Q=fQ=kQ!$}a^!$|t-=eQ=j!$|t_!$|C';UQ=dQ=iQ!$|3M;WQ52Q=!#dc&=iO2O<OBOBS=m!#dcvHQ1[Q!x#%n!$J:+=j!$J:'=k!#T,&S=o!s/'p!$J2/=j!$|/3=q!$J5/!y'%r!$J5-S=s!$IHQ<{Q6NQ!sl$127S=tQ<|Q=op!#f1t!xd0!#eQ;g!#eQ%uO3S=v!#eT1!#eO7=Df4!$zV,!sC+sf4!#ea%4O2S=w!#eJ$x!#LbB!#KvE!#^f%!s}$yQ!$vG$x!#pf+!sE&7O2S=zO3S={!#?|'|!#MfB<X!#`mY<9Q=FO7S=}!sgC!uWF=zg03[NS=~!s4%!'%0&MO2S>0O3O3S>1Q;xQ=y!uQ'>!#~^C!$#pC7!$uO00!2FE$3S>!$Lb'7S>4!#a%Ti3H4__x!#`g$H!s:$!$uD1y!#_z&f0O2!#^q%1O2S>5O2S>6Q<]!#_N+!s9$7f6O2S>8!s^&4Q1Jf4!v>$O2S>9f5!#83%XQ1ff4!2#|%!#_VP3H!#Pt$f0Q!$_W$!$gk%!1|,/!#7Y%VO1p+069p+06:p+06O!#=4$!v1%!#_1~!#_1~!#_1o=[Q3q!#O&$2!#O&>G!#O&AH!#^~3w!#^~0LQ9v!#^~/!,#B%Q5`!#Cj$!#^~%`Q!#^~+`!#^~4`!#^~%`!#^~+`Q:8!#]XN!#_P~!#_PD!#^~~!#^~~!#^~~!#^~~Q1yQ4UO2S>:O3S>;!#^~~!#^~3U!#^~~!#^~~!#^~~!#^~~!#^~~sQ5^!#^~=`!#^~W]!#^~EK!#6zAL!#6z0MQ9u!#^~6Vp!#^~~!#^~~!#^~~!#^~A!#3<$<!#CU'=!sdA><!#^~aUO2S>>O2S>?Q1fQ>>!#^~~!#^~~!#^~lJ!#^~XM!{|1PQ9t!#?f-!'7N,!#Vg$!s0'p+01H!$A6&!sE,!$=>'!%,O&!#^~~!#^~~!#^~9=bQ=cf0!uV&!#]X~!#]X~!#]X3!x0,!#]:&!s8/!$?V0!s?'O2S>@Q1f!sc2S>A!#L,$!sC4kO2S>B!#\t$>@Q>A!s+$BQ;M!s/$@!#\t%>@!$?kE!zO5!$?y&!tm,!#\t%!#ZCw=nQ=pQ=qQ!#Y%V!#Xu~!#Xu>!%UA$4O2S>C!s:'!%Wa%Q;h!s+$i!sa$[O2S>DQ;eO3S>EQ;k!%Ul/!s|2!s_$>D!$@j$=u!$@C5!#Yo7!$@L64Q=w!%US0f4Q;sO4f1!%V%,>F!#Y|e<7!#Y`%4XO2S>G!#Y|$!#Yc+>H!#XX_!$9O$>G!su+!$?9w!$?-$=!%WG'>J!sVBzQ;x!$?o&:O2S>K!sa+L!%Q9-!tqP=P!#\'$>M!vQ`!#[Z$!$AK+>N!su+!#ZV+!#KBR!#ZP@0f3O2Q!#ZF$OQ=!1{5$HQ25!s>$1Hf3!vE&P!#5%%7f7!%$k'5Q1Jf5!#ZU%f4!sH'Q1ff5!#ZRD!#ZXH!#Z@,!$:Y/!#Zl+p!#ZX/Ip!#Z]+:!v6$!#Z]~!#Z]~!#Z]r4G!#Z]EO!#JaAP!#Ac0QQ9s!#ZK/!,sp0!$?P/2e!#Ac&!sE,!#Ac'!s9'!#Ac+S>Q!#Af~!#Af~!#Af4Q!$Y}~!$Y}~!$Y}+S>RQ:!2x&,!$Z/+!s8-!#A^0!$ae,>SQ1f!sc2S>T!#39%!sC2;IO2S>U!#A^%SQ>T!s+$UQ;M!s/$S!#A^&SO2O3S>V!#AaA!zM5!#Aa&!tp/W!$Zf~!$Zf~!$Zf[Q!$oOn=K!#S6F!#<],XO7S>Y!#o\h!$QI,S>Z!$nmI!#;-$0O2S>[!#Sa$!#;1$\O2S>]Q1YQ<]Q1ff1!$n`7!#52/6!zp$!|V%!$nf~!$nf~!$nfsR!#]IE=!}x%_!#9i=Q!#mH3r!#mH0RQ9q!#T`/!'a$0!wo01F!#9{3>QQ!#512!#Oi'!s8-!#51%!#4Z2!#OW$`!#4w8!#OW$a!#4w+`!s+$aQ!#4aV>W!#O5~!#O5~!#O5[!#4OX!#3[,>4!~jG!~K2G!~K3Q!~8~!~8~!~8y=[Q4U!#Dx1!}v@R!}v1UQ9p!#Da/!-C;%Q5Pp+02i!#x-&P!#DL+5P!$yH~!$yH~!$yH}!&#[%OO2S>bO3S>cQ<0Q>c!$?CGQ!$yE/!sl&dQ>d!$?L&Q!$y-~!$y-~!$y-05P!#~=+P!#Ev25PO2S>eQ1f!sN'S>f!#7o%!s<'!#Ea$g!#7h%eQ>f!s+$gQ;M!s/$e!#Ea&e!%6SEPQ5P!$$-&P!$y-~!$y-~!$y-]!#7uc!$oG\!{~-!#Yx?c!%4hU>!$4L+!%4R%!|]$h!$?T$>h!#Dm5Q!#DZ~!#DZ~!#DZzM!#DZET!#WBAU!#9_0YQ9o!#Cs&IQ=8!w]&!#f^$HQ:5f0!w`$!#q`+!t&%2M!s\&!sQ'!#oS'!sI/!#9}~!#9}~!#9}1!}H6!$C\'!#h@/j!#h@h!$@`$<7Q!$@U&k!${?,!3Zp%2S>!%?N'!$1<M=9Q!#;O$m!~O$l!$11+!#d^E!v&&!#dC%Q1Jf0!#c^&1!#cv&!~;$!s5$5O!%e}$!#cL4!#uo-!#P00LO!%wR%pB!#<@~!#<@~Q1H!{{$!#sg+eQ:5Q>i!|V%:9!s1%!|&~!|&~!|&1!%#;A!%3J,!%2dD!%/sD!%-YD!%,MD!%+6g>m!#;mHm!%+6o!s+$C!s+$D!s+$E!s+$F!s+$!%'fB=SQ=UQ=WQ!%&T/!}c$4f4O2S>n!#8H%!&b]%>o!%&^~!%&^SRp+06Dp!#ny&J!%&^/!#3,~!#3,{O3O6g03\1S>pQ2FQ>iO2S>qg03]9S>rQ>i!#3$~!#3$~!#3$4!zF,!#<;%!#~Y:oO3!$YP$>s!$#'-!%@o2!sV+kO3!$$C05O2S>t!s:&!$$L/n!&9u'!%AN&!$#_U5!$ZJ%!t5$uO4S>v!$#l/5!$#l&!s]4!s68=wf5!&W#0O4!#?$e=zQ>GO3S>w!%9l0!#5rA!$#bx!%<c-3NO2S>x!#iS'y!#6?Ax!$$E/O7S>z!$#bZGQ>X!$$H_H!&SAb!$Lj$6Q3`O1S>{O2S>|!#9DS!+rC'!sl%}O2S>~!#9W3!$%4Ti3I4__x!%>G$I!#9m/!}x8!#D1$1f4O!%=x%>7!$$e&Hf5f!1ht&f8Q!$%J&!$]-$6O2S?0f:!s:+>{!#9}%5!|c$?!#O~%?!sf$fQ?2Q>}!$%Y`3I!#:7-!$%e%6!$rz+Q2P!s0&!$]V,!#Eo34p+065p+066!#:%'JO<!vt$!#9|~!#9|~13?O2O6!#ON$Q>q!#OO-!#F7%1H!%{X%9XO2!s1'OO2!#Pg5Y!#Pg0bQ9n!$Y+M!%;x~!%;x~!%;x<!$[NG!$[B\!#Cw7!#D1>!$o6>f!%Uj,!$==-jQ;gO3!&ku'!$<b3!#Rm6!$<Y2!#<<4=w!$or/!s2/3!#;U0!#|TY;{Q=F!#8<E!s=9!$]mZ\O2S?3O3S?4!$]m:!#:SS!#~-:<!sZ<H!s@<L!s@<N!s@<Q!tP<!%S78<O6S?5!s[R=O6S?6!s[R>O6S?7!s[R?O6S?8!s[R@O6S?!&l=_!s+$!&-Q%bO2Q<?O!&lP'gO2S?!%\/%!#Zp+!tY:AO6S?;!%\/&!s$3!y}'g03^ES?<!t~\!#pF&9^O2!$y,%!s?$>l!#p_&MO2S?=O3S?>!u%BBO6S??!#@&&!$B4Y!#R_Ei3J4__p8!s4$Ji3K4__p9!s4$Ki3L5__p10!s5$Li3M!s5$1!s5$Mi3N!s5$!#db$Ni3O!s5$!%Y#$O!#6fV1YQ<If4O2!$hP/4Q4\O2Q1IQ<Gf5O!'4u'Q1Yf7!#AY&If4!&m4+!#Ax$1Yf9Q1Yf:Q1Yf;Q1Yf<Q1Yf=Q1Yf>Q1Yf?Q1Yf!'1<&3hf3O2fAO2!s$9!+ai%1If3!xN$!tA%5!#`T$C!#BG9!$Dn=p!#UFE!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!&Yt$!-Vh&9`O2S?@Q1Ife!+^7&3jQ3_Q3^Q1tQ3ZQ1pQ3YQ1mQ3XQ3WQ1dQ1ff!'><$f!&Hu$,2spfef;fjp+05mO!+xE$!$l7d!$l%~!$l%~!$l%~!$l%%!yt+Q4^!yu$S?AQ5!'HO%?@Q4_!#Dj$!sM+!#E%%]O2S?B!zO'!&A|&uO2S?C!#3t%D!#h0'?C!y6&E!s4$B!y7&!#Ej5b!#Ej0cQ9m!$kR6]p!$kR~!$kR~!$kR~!$kRA!#@y$F!#T{&?G!sdA?F!$kRa\O2S?HO2S?IQ1fQ?H!$kR~!$kR~!$kRl]!$kRXc!$>&3l!$>&0dQ9k!$3D/!-gB%!|8&E!#xI%4]Q!$/H'4]!$3D~!$3D~!$3Dt?FQ<0Q!|%+!$3'J?HQ?HO!&BH~!&BH~!&BH=4]!$2~'!s1$!&BH&jQ1f!sC'S?J!#[Z$!s<+;IO2S?K!&BH%jQ?J!s+$KQ;MQ6j!s%$!&BH$j!$2sD!+}-$!$2s$4]!$2s~!$2s~!$2s~!$2s7!&@]g!{n-!#8nE!$2sP!&@G3!#8t$LO2S?MQ1fQ?L!$2v6!&@:~!&@:~!&@:zg!$2vE\!$2vAd!#9K0gQ9jp+01CQ7ieQ7!#t{C!|m/!}#%!#8bP!~[&!{J3!$0`D!#S,\!$0t$>lQ?:O3S?NQ!#Tu&!%\j,!sl@h!|,$N!#AH+!|{'!#TifeO2O3S?O!t2$>!t_I!#U;0!#H2$P!#WA%<!}OL!s+$!$2J&!,4_,f1!#X<%Q!s-&R!%KO$HQ<jQ?Q!#QS01!u8$S?SQ1If2!#QV%!sB&2!ti$!~O&UO2S?TO!$3-9!+2\&SfA!$2x-!}?~?i3P2U!'8r$P!uF+p,1S!uH&U!#L~/V!#L~78xO2S?V!sX$Q!#Lh&!#L]%V!$P$$!#L]6g!}:1!'x&'!$ZV/!,9V/!$&Q++01!#C^&!sC,!$L-'!s8&!%04~!%04~!%04B!,6K&!%03~!%03~!%030!x,'!$mR'!s7,!#BY%3WQ1f!sO1S?W!#B_$!sB2!#Be$X!#Be$3WQ?W!s+$XQ;MQ3!s2$!#Be$3W!%/uE!z43!$m8&!wF'!&Ht~!&Ht~!&HtnQ1!#|Y1!#qn3!$-_8!#r11e!$/o$?Y!#qqH!$-r<6!$-r%6O2O4S?Z!$-o/6!%br86!#rd9>u!sX/S?[!'^u%?\!$ovZ!#oUo!#<OH={!&H}2=Q!#kI&S?]!#rKB!#?@FyQ!%2H4?^!$17{!$0WI!%d5&O7S?_!$2Jy7F!%0i,?`Q?5!$1+[<9Q?6!sd->Z!$/F+!#nHX3Ii3Q4__x!&Fa$!'3E%!s2$!#n\<!~?G1Yf6!#lu&f8!#lz+0Q>5!#lz%S?af9!#l3&S?b!#l3&f6O!%fK&!s?$cO2S?!#?4$cf7O2S?eQ1YQ?eQ1Hf7!'[v$S?fQ1YQ=Vf>!#8B$;:!'xU$YQ?0Q1ff6!$CCD!$0JM3!'5`/p!#mA9!$C['!$CX-!%3^'!$0t%V!$0t/!%gL0!#@Y,!&GV$!%3v+;p!&G`+!,f/$!$m|~!$m|~!$m|s\!#ObEh!#ObAiO4eg03^iS?g!#ES$O2O6!s$Sg03_JS?h!t%/!+?e%~Q:2O3O4S?ieQ?ig03`Q!s?$!tV'3Q<T!4];$8QQ9i!s/'!+@N&!+A%+!+AL&!+A^+!+B3&!+CN&Q!+D@+R!s\4!+ES'!+Ev&!+FQ'!+F~'!sS,!+H%'!+Hd&!+I9'!sJ,!+J<'!+KJ&!+Km'!sJ,!+M9%Q8~!#IG&O3!s$SS?jf0O4Q!v}+3Q<TQ?jO4S?keQ?kg03a_S?l!xo$!2tN%65Q45O2S?m!3w-3!sD&>O2S?nQ4?O3S?o!sG6AO2S?pQ4BO3S?q!sG6EO2S?rQ4IO3S?s!sG6KO2S?tQ4OO3S?u!sG6QO2S?vQ4RO3S?w!sG6TO2S?xQ4WO3S?y!sG6ZO2S?zQ4`O3S?{!sG6bO2S?|!31D,S?}!sM6eO2S?~Q4gO3S@0!sG6jO2S@1Q4lO3S@2!sG52rO2S@3Q3wO3S@4!sG53zO2S@5Q40O3S@6!t162O2S@7Q44O3S@8Q5iO2S@9O2S@:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@DO2!,I}$?lQ?oQ@D!,N+$?lQ?qQ@Cp+04e!s4$sQ@Bp+04a!s4$uQ@Ap+04]!s4$wQ@@p+04Y!s4$yQ@?p+04U!s4${Q@>p+04Q!s4$}Q@=p+04MQ?lQ@0Q@<p+04I!s4$2Q@;p+04H!s4$4Q@:p+04D!s4$6Q@9p+04@!s4$8Q5ip!-i'$d!$M'&!s$7!vZ,?mQ2sQ!'dT'5!'dT~!'dTZ3!'dT13!'dTQ3!'dT'3!'dT'3O!'dT,3!'dT-@EQ8vQ8uQ8yQ4;O1O2S@FO!+cN1?n!vU&@EQ93!sD4p!sD,8|!sD4r!sb-@!sD4t!sb-!+SI'M!tV%G!sT4v!sT-y!46-$@H!sL4x!t@-I!sD4z!t@09]!+X$$@!sO5|!sO-x!sD4~!u/7f!u/%J!sT3@1!sT7k!sT%K!sT43!tq14!tq&L!sO45!s}63}!s}%M!sT47!sT7!+WU$@N!sT&!0<p4!s$/S@OeQ@Oeg03b:Q@E!#4Y%?Q7R!'o/$cBS@PO2S@QQ!-WV$@PQ1[Q@FO4Q3?Q!s=/4=Q93!s=6@Q8|!s=6DQ9@!s=6JQ@G!s=6PQ@H!s=6SQ9I!s=6YQ@!s=7aQ8x!s=6dQ@J!s=6iQ@K!s=5!-@=&@L!sB53yQ@M!sp61Q@NO4Q3GQ@!#>@AS@RO3S@SeQ@SQ?lQ1!,ls$f!#G`$aO2S@!%IJ%!#pK&p,!4Lt$@U!sM$2sp!sN&VO2S@!&j^$!#[`3!sH%XO2S@Y!ss'm!sH$l!sH0ZO2S@[!sH'p!sH$o!sH0\O2S@]!sH't!sH$s!sH0^O2S@_!sH'!5Gx$!,gs+!sI$`O2S@a!sI&!%=z2!+_Q$2!5W}$@bO2S@cO2S@d!u|/!4X@,2S@e!sh$E!sh2!27R$@fO2S@gO2S@h!sh0!#7S$4!sh%iQ!&F;'4O1Q!s[%jO2S@k!tE1N!s[-l!tE$N!s[1mO2S@n!#=c%oO2S@!wt$qO2S@rO2S@sO2S@tO2S@uO2S@vO2S@wO2!xl$dQ@T!#f,~!#f,&S!#f,5V!#f,5Y!#f,5\!#f,5_!#f,2<[Q<^!&88'p+06M!$x=~!$x=~!$x=,!w`&!wT/!wl/!w`~!w`Q8!w`$L!w`0!#c_&!#W{$!%Q\k<YQ=1O7S@x!$SPI7Q7FQ!'B&+@y!#Z~G!%eD'Yf1Q=3O2S@z!%E4$!#3X${!#X/3Tf0!'fB+!z<~!z<~!z<1O4Q?lQ@WQ@w!s/$UQ@V!#32~!#32~!#32-!zPs!$-9@:!#~4/S@|Q<YO7S@!&K++!+#bJ!zP+Q1HQ3gf0O2S@~f1O2SA0Q!+#_6f0Q1b!#{,$+06N!#5g~!#5g~!#5g~!#5g~!#5g;!s%D!#60r!s@;i!s@<!';#;!':d<!$b1<!$ao~!$ao-!$aT<!$a9<?7!$K`G;!$-a+!$^^?Q!#9VKB!%0GEB013J!s+$K!s+$L!s+$M!s+$N!y_K!'zI%f2Q!'5`3!#mp1!$[R5Hf0Q3U!#OF<Q!#;P6!#l;@!s+$!$ZVAf0Q3i!$Z1>3VQ1d!#51&5U!%1&~!%1&~!%1&,!#<\$YQ@vQ?lQ3WQ@X!#<\~!#<\~!#<\~?`Q<Y!|~-!#<+Uf!+oS%f1O2!#;~;k!#s:-!%D&~!%D&~!%D&/!#<&~!#<&~!#<&<Q1!$/5C!$/+?=B!#Xc%A1!$/&3SA2!zk+!$,YD!$'aD!$'%f!$&8[<9!$%c0@y!$${b!s+$!#:iB!wtD?bQ?dQ?eQ!$#[$?e!$#[$ff5!#M}$A3!$#F~113E!$#@$!$#=4T!$#='T!$#=/T!$#=;Up+067p+068p!$#G&MO!-f/$!#:6~!#:6~!#:6+[Q@uQ?lQ1mQ@Z!#[x~!#[x~!#[x/!#:3W!$3i@Y!$N`0!#:ALSA!$GC$H!'fL%!#:41SA5f!/|K+!5;I$O!+]h$!#O3~!#O3~!#O3~!#O3~!#O3F!#5?5!#9C,!$AD4?Z!+xF/6!&Ix$!%4\22!$Ar3!$@q&!$@n~!$@nK!#NTV!$AJH!&~U2!+yA%2SA6O3SA7!$Ah2?6!#NW7!~0W!%Kl$A!~04!#=X[!%JC\PQ?!#Pu2SA!#=[~!#=[&B!%ZgK!s%,!#Pg<Q?af;!#PO/!#>?1@O2Q!#>5~!#>5$!s+$!%[8/3m!#Pk1!#>GPl!#>GB!$>Y-!#>G~!#>G~?lQ@]Q@tQ?lQ1pQ@\!#>G~!#>G~!#>G/A4Q!#<N$o!#<N'HD!#<N~!#<N~!#<N~!#<N~!#<NN!#4%5!%J\2eQ>sO3SA9!$W@Gtf3Q!'xx%!#<u'!#eCZ!#dg~!#dg{!#<wX8O2SA:O3!#<o35!#dL;!#phm7GQ;xQA:!#>5-!t6+A!%o3|B!#ej3!zbJ!#eTG!$TK'?c!'tJ&:!#eJ3!sM&!$2G$f3O2f<!s<%<I!#SG&3!/`a,!#<%D!#f1Z!%]H%?Q3l!#ew7!$/J+!#<$$o!#;l1F!#S'~!#S'~!#S'8_Q@sQ?lQ1tQ@^!$/}~!$/}~!$/}7!/&s$1aO!3{p+p+06I!$02~!$02~!$02~!$02~!$02~!$02/!$~NN3\O2SA;!$g{%!$08&!#ujV!#t_-!#5^%3\O!6_$&Q!$0D:t!zS~!zS~!zS=!#3V%aQ@rQ?lQ1wQ@`!#3V~!#3V~!#3V72!0\#,p+06H!$,r~!$,r~!$,r~!$,r~!$,r\!#UI5!#HL'A1!$xXL!&#W+=wO4!&#S-!#^9'>v!&#u';s!,Wv2!#^4Z!$,|~!$,|~!s@;!%gY;!%g>`!'+J&2gO2SA<!#IZ3!%fh9!#_U_!tI%!#J|%QO2SA=!&&|&@O2SA>!tT%A<!#_vI!#JuWE!t1$!%:4'??!uKb!sw&=!u&a<9!%i;:CO6!#x$s!$3egB!%hq[yQ!$3fK!%h:,!#>q&f2!#MP&?!#MP2!#MV&!%iC$f5O2!'-d$YQ?0fBO2Q?0Q!'-b$E!#beg!%hQo<_Q2HQ3k!$5&@Q2EQ2BQ1}!#N0$!#<S,!#N1$Cp!&+Q&E!#N;$!/b3$!#Ac~!#Ac~!#Ac+dQ@qQ?lQ>SQ@c!$5P~!$5P~!$5P~=K!$5Pb>[!$5I>2;!&3]0G!#CZ~!#CZ~!#CZ4!y]~!y]~!y]y<Y!&?U0!$Y4E!#P5$@b!+W='!#OuT>\!#]n$1!sm$!z>96!z>~!z>~!z>>!#51%hQ@p!s/$eQ@g!$Y9~!$Y9~!$Y9~!$Y9?!#gO$!$0e+!$D,b!#eP+!$D2A2?!#d-,+06F!#5g~!#5g~!#5g~!#5g~!#5g~!#5g/!$UXE!'P@%>!#5Z+!#6AVf!+fX+A?!#_;Vf0!tR%!#6K&f!#6K:<!zz~!zz~!zz>!#6K%kQ@o!s/$iQ@jp+05!$S,~!$S,~!$S,6!#Z14!$Ks+!'\E4SA@!{e+!+6VD!+5RD!+4iD!+3k,A?O!&;}^!uf2>6Q1YQ=X!+1o$!&8R%1Jf3!+22&AA!'V^$ff3!{\1!#O5G!+1|4!$1v0!$2J'p!$1r&Mp+06OO!uI%!|D~!|D~!|D/nQ5i!s/$lQ@m!|?~!|?~!|?4!$+p>>E!|?7!#cU7=D!+~P%!$+me>JQ<>!$>gE!&s5C!'a0,<XO!$%D^!#Z>2YQ=T!#Y+&<I!|~'AAf2O2Q<I!$#YR!#X#%;p!'`'6!|_&G!|_~!|_~!|_9!|K~!|K~!|KA!#9g5nQA9!|N=!'n>D!'mSD!%b1[=FQ!'kqaG!$31-?!#eF^!|u<yQ!'jm&f6Q!'j[,8!#:c$4!#:c<!#:iC!}/06!#:Z,!}9>!$Ef+!}C%!'j9/!#:w~!#:w~!%NC:Q!%;H,g03dJSAB!%N?%6!%N?~!%N?Z4!%N?14!%N?Q4!%N?'4!%N?'4!%N?-4!%N?-ACQ8sO2SAD!zI$QAD!$&~&!%>w-ABQACQ8tO2SA!7\8%AE!sO=97O2SA!0p4%AF!sO>8O2SAG!sO&G!sO>9O2SA!-WY%AH!sO>:O2SAI!sO&I!sO>;O2SA!-ER%AJ!sO><O2SAK!sO&K!#^8$!sO8EO2SAL!sO&L!#OF$!sO8FO2SAM!sO&M!sO>NO2SA!-sQ%AN!sO'!%M;:SAOeQAOeg03eNQACQ!%M0$6>Q1yO2SAPQ67!+`3%8sQ1a!%Ir$!s=0t!s=897!s=98!s=99!s=9:!s=9;!s=9<Q@bO4SAQ!s@4EQ@fO4SAR!s@4F!s@&S!s@4N!s@&TQ3GQAPO1SAU!|\9SAVO2SAWeQAWQ?l!}>$!w\'!|r+6!|r+6!|r+6!|r/6O1O1SAXQ4~f0O6SA!-uY%AYQ1KQ23O1SAZO!&O{&3SA!%K}$!t:OAX!&Mb&!t0%!#e&$QA\!#Uj%!t$']!t$W50!s{%^!s{&^!s{2_!s{X!tx&!1#P%A`Q!uz1a!%K>$AbO2SAcO2!%U&$fWSAd!t',f0!%m6$23!tN/g03goSAe!sN1SAf!t9&f!t90eQA[eQ?lQA]QAc!t5%iASAg!u0,!t5<jYSAh!sN1SAi!t5&i!vE0eQA]!t5%_QAbQ1yQAg!v0,!t09QAh!sI1SA!+hv%Aj!t'3_!t'%aQ5i!t'$dQAX!s|;e!sB&SAk!su&k!v13ae!#<2,!xN2g03kkSAl!#<#%8!#<#~!#<#Z6!#<#16!#<#Q!zx=!#;s'm!~-%3SAn!vd&n!vd0!{|3AlQAm!}]-3SA!'?]%Ao!x<0!s_9!}<$3SAp!sZ&p!sZG!t6&q!sZ&q!to1!#92+SAreQAreg03m0!xF&7!xF~!xF\5!xF25!xFR5!xF+5!xF+5!#7S-5!#AG,Q!#9014~QAZ!s=6!/:n%2>!sB550!s=91!sp%!#9o,2SAseQAsQ?lg03n9SAt!%v3%7QAmQ67g03oASAuQ3=Q9aQ3KO4SAvO4SAwQ1YQ!sU3Q!sP&[!/FD%9^O3SAx!s^&yO4SAz!s^A!/Ej$!s^%{!s^&|O4SA}!s^?f!sP&~O4SB0!t0BA!t0+B1!s^%B2O4SB3!s^BJ!s^,4!s^&5O4SB6!s^?_!sP&7O4SB8!vRBuQ46Q5>O1SB9Q46!6w0$B:O3SB;Q7JO4SB<O4SB=!snG3|O1SB>Q5jO3SB?!sf&@O4SBA!sfDB:QB>O3SBB!s^&CO4SBD!#;f$BEO2SBFO2SBGO2SBHO2SBIO2SBJO2SBKO2SBL!%_y%!~w$!&I=,2VO2!#WZ~!#WZ&U!#WZ5X!#WZ5[!#WZ5^!#WZ5aQ!#rUi!%S1,!$=?E!&mZ+=O3SBM!$%$VA!&x~$!'g3&MO!&Oh6!%Sd1PO3SBN!sy$!#^[~!#^[~!#^[~!#^[,!z#~!z#a!#yV_!%b@+BOO7SBP!#yTI!zm+!&X[%!&c++!#yTX1aO2SBQO2SBR!{+$If1!&Wz$!1Bn+!{+3HQ!2Gi%!1d8%!{6+S!t?$!#\S~!#\S~!#\S$!#BK'!&XP$Am!&~:$BT!&[?/QBT!vD,O2eg040GSBUQAmQ9aO2eQ3=p-0g041LSBV!#8I%AvO3g041iSBW!#8j,g042mSBX!sL-SBYO4Q!sv%BYO2n010!s#$20101eQAw!#J8$zQBL!#8U,Y!tn+5X!'$P$!#8]~!#8]~!#8]9!}_6!$V]0!%5]4=DO4O4SBZ!~-D!s=9!#9;F5!$OTI!srF!/-m'!#ro/SB[!'BZ[<9Q<i!sv/AO8SB\!#iwM!#}U,=6Q6FQ<D!~x%SB!$5a%Q1YQ<D!+UZ%!#;Q%!&~O%!#3K%SB^!#ic9!#}B,5XfCp+06OO!'1_$!#3Q~!#3Q~13?g043JSB_Q5V!}6~!}6~!}61!},4!|o&!|c,!$Ys[<4!#;Q'`!#;DA4!sV$:!$6Q+!{$:!#7l+5VO2SBaQ1HQ5VQ3QO2!-iR~!-iR~!-iR-O2!#:H8{O2SBb!'?L&!#:H%b!#8X+O2e!#9K%Ax!#:C'Q!#:>+yO3Q!#:9/Q!#:4+yO3SBc!#:4+c!#:45z!#:4$}QBK!#:4+3v!tZ+3u!#:4~!#:4~!#:4R!#9e~!#D3%3Q<s!-h,'!#8+'!#8w/!#84Z!#L=,3q!yb$!#87'!#7mF3uf@!#7m~!#7m~!#7m1QB_Q3q!#7h~!#7h~!#7h~!#7h-s!#7h'd!#7hAs!#7hS3qO2SBeQ1HQ3q!#7h~!#7h~!#7hJ94O2SBf!#7h1f!#7h7{!#7h6|!#7h=|O3SBg!#7h+g!#7h5}eQ?lQB0QBJQ?lQ6gQ1HQ?U!#\E~!#\E~!#\El!/14,!{xF!',z+!#TEN!/1Q&Q?TO2SBh!#T,7!&?Y+O!$V_~!$V_~!$V_~!$V_4!#c0~!#c0`!&?:I!'5P$!#[0X@z!}w$S!#Zm=d!yf~!yf~!yf8!#G=8xO2SBi!'3s%!#6S&i!'4A$!#6S09f!#6S6~!#6S=~O3SBj!#6S+j!#6S4B0!#6S$3QBI!#ZK,m!#ZK+l!#G=~!#G=~!#G=~!#G=R=]!#G2~If1!,%H$!#G2Q5lfO!#G2~!#G2~!#G254G!#G2~!#G2~!#G2~!#G2,=\!#G2'k!sVA=\!#G2S4GO2SBlQ1HQ4G!#G2~!#G2~!#G2KAO2SBm!#G21m!#G26B1!#7]5B2!#7]<B2O3SBn!#7]+n!#7]53!#7]$6QBH!#7],`!#7]+_!#7]~!#7]~!#7]~!#7]R>;!#7]wBh!#7NQ_fE!#7N~!#7N~!#7N6U!#7N~!#7N~!#7N~!#7N,>!#6v&SBo!sVA>:!#7NTUO2SBpQ1HQ4U!#7N~!#7N~!#7NKJO2SBq!#7N1q!#7N74!#7N65!#7N=5O3SBr!#7N+r!#7N56!#7N$8QBG!#7N+4_!$5%%A!#7F~!#7F~!#7F~!#7FM?4!#7Fw?M!#7FP4^fD!#7F~!#7F~!#7F6\!#7F~!#7F~!#7F~!#7F,?!0+n'Bs!#XmA3!#7FT\O2SBtQ1HQ4\!#7F~!#7F~!#7FK]O2SBu!#7F1u!#7F69_!#7F67!#7F=7O3SBv!#7F+v!#7F58!#7F$=QBFQ!'+2%!tp&!$PE$B9O2SBw!tj'!s;&:O2SBx!to&!s[&B9!s>&yQ!2Mj%44kSBz!tj+2sQBwO1SB{!'I~$7JO3SB|!#8N~!#8N~!#8N0Q!$?Mn@|Q!$>x$!%1;,!#r_\!%r@0!x?%~O3SC!$@5'C!,9^P!xU$C2O3SC!$@61!/=sJ@~QBQO2SC!'|G2!tl$C5O2SC!9OR$!s;$!t>$7!z,&!#:,-!'q0&+06PO2SC!t@%!#9u~!#9u~13?!}C$yQB|!#9x~!#9x~!#9xO!z3@B~Q;xQC!%A[&!#9/;By!#8l~!#8l~!#8l+g045kSC9!#6&'BwQ56!$UA~!$UA~!$UArC1!$TaRC6!#p]4Q!$TA~!$TA~!$TA~!$TA~!$TAq!$SMPC0!&-P&4O2SC:O3SC;!#wQ\!$SG&QC5!sx$!#wY9Q!$S,~!$S,~!$S,+Q6:g047:SC<!$jF'56!#D-%!'Jn%!vr%=!2V2+C<Q6?Q1Hg047T!s]+1!2d\,!0]u'!#:w~!#:w~!#:wl!%][$C!01#CC=!#:w6SC!xq%!yg~!ygqO4SC?Q1=!#JE&wg0486SC@Q1<f0O2SCAO2Q1fQCAQ1IQBwQ:6O2SCBO2!'aN$4f1g048`SCC!sj+Q!se%1O2SCDO2SCE!sh$DQCBO2SCF!#K\$!s<+!s~%3!2FQ%SCGQ;LQCEQCF!sJ3!++{,34O1SCHO2SCIO2Q;NQCEO1!+,Q@CDQC!0ji&!tg%JQCBQCI!-k69I!-k6EI!sS&!0i+5I!0i+9CKQBwQBw!sZ&BwO2Q:6QCHQ;XOBO<O6f0O4QC!#y#~!#y#'X!}D6[!}D6^!}D6a!}D6dQ!#N94!#9H5!+B2D!#MjVC0Q!+oh/!#hl@lQ7FQC!'8?+!#O5_!,ME'?:O3SCL!tWT!#;`%L!sg&!$ov'7SCN!#a_H!zu'!#Nr$If0!#No%O!,M/$ff1Q1IQCO!#8p%P!#Uu,?Qf!s3$ff2Q?R!}=%Q!#b94f0!~9&R!$hO%fPO3SCR!tZ$!#<E~!#<E~13?i3R3Hx!+hk$RO2i3S2HxpB013!%TQ$3O8!%F,2Q!$hY$!w$%S!#[d+T!#Ro%T!#Yv,!#Yk&Q!#Yf0CSO1g049GSCUQ1JQB:!su$!%W|$JO3!#\N%!#\-0;O4!#\V4<!#\V=<O3SCV!#\V'CV!#\V5=!#\V$AQBE!#\V8>O2SCW!u\%5k!#\I1>Q5jO2SCX!u\9WO1SCY!#\D,CZ!#\D~!#\D~!#\Df!#[}w!wf$[O3SC!$/k'C]!#[}O!x1%^O3SC_!#[}U!#[r4!ta$`O2SCa!#[r'5j!#dg'!#3c-Q!#[a~!#[a~!#[a0CXQCZ!#Gh~!#Gh~!#GhlC[Q;xQC^!#GhCX!#[a~!#[a~!#[a+Q!#[\,CW!#[\~!#[\~!#[\v]!#[\Sa!#[\~!#[\~!#[\~!#[\~!#[\~!#[\W\Q!#[Q$b!#[Qf`!#[Q~!#[Q~!#[QJ!#Tf-CWQ!#TW0CW!#TW%c!#TW,Q!#TR'CW!#R_%d!#TH&cO2SCe!#TH%d!#S|+CW!#TH,fQ;LQCdQCe!sJ3!#T8$g!#T8%d!#T8HCJQCcQCg!#T,_CK!tN$!0:b&CW!#ST9f!#ST~!#ST~!#ST~!#ST@\!#STTb!#ST4!#Qu]>O2SCh!#Qu0h!#Qu%!4vV$!#Q\6Q!#QG~!#QG~!#QG+!s+$R!#[~$!#Q:D!vE$j!#Q:-!#H7,!~/$!#NY9jO1Q!#Q2$5j!sm$!#Q2@?!#Q26@!#Q2=@O3SCk!#Q2+k!#Q25A!#Q2$DQ!&-v$!uR+Bx!uG%CW!#P}1:!ug&l!uJ8BxO1SCm!#P}-n!#P}~!#P}~!#P}~!#P}OC!$8a'Co!#3:F!#PK]C7O2SCp!xh$`!#P:~!#P:~!#P:ElQCn!#P:~!#P:~!#P:m2!yu$[!#P:Cl!#P:~!#P:~!#P:8Bx!#P:~!#P:~!#P:vo!#P:Sp!#P:~!#P:~!#P:~!#P:~!#P:~!#P:W3!#P:%q!#P:f7!#P:~!#P:~!#P:VBx!#P:1Bx!#P:%r!#P:7Bx!#P:%s!#P:&rO2SCt!#E1%s!#}8,x!#P:,uQ;LQCsQCt!sJ3!#P:$v!#P:%s!#P:LrQCv!#P:bBxQBx!#|h&x!#P:9u!#P:~!#P:~!#P:~!#P:@3!#P:Tq!#P:o:O2SCw!#P:0!$,+$SCx!#P:~!#P:~!#P:mCT!#Mf%j!#P#-!#M[8CT!#P#'B>!vy$!#P#@B!#P#6C!#P#=CO3SCy!#P#+y!#P#5De!&C~9g049g!s~/!&;R$!t%$O2SCzQAvQ3?QCzQAy!s/'|!s/'~!s/&B2!s/'5!s/'7!s/'<!s/'@!s/'CQ3GQCz!&$e8SC{O4SC|eQC|Q8PQ7RQ7RQ@PQ1yO2SC}Q6>O2SC~QC~Q7RQ!s7$p-0f0!sM+p-0f1g04;0SD0!2Pq%67Q1=Q6>Q!,_U'!&+7$>!&+7~!&+7Z<!&+71<!&+7Q<!&+7'<!&+7'<!&+7-<!&+7,f1O2f0O2O1f!1yS$3T1si3U1kn200112N00012113T13U!s:&7!s:&2N12P!|4$7SD1Q67!wV%Q67!wQ%Q8uQ5TO4Q56O4SD!y<%~!sN7{Q3dO4!,c|+SD3!sS<94!sS44!t$=uQ5Z!tP+5!sN=xQ5V!sN+6!sv@j!sN+7!ts=A!ts48!tK?3qO4Q52O4SD9!tK@]!tK+:!tK=J!tK4;!tK?4G!tK+<!tK@R!tK+=!sv@U!sv+>!sv?B9!sv+?!tF@M!sN+@!sv@>!sN+A!sN@:!sN+B!vc=]!vc4C!ts@g!s{+D!v;@\!sN+EQ3GQC~O1SDFO3SDGO3SDHO3SDIO3SDJO3SDKO3SDLO3SDMO3SDNO3SDOO3SDPO3SDQO3SDRO3SDSO3SDTO3SDUO3SDVO3SDWO3SDXO3SDYg04<5SDZ!#5g%7eQ3!6pt&:6f!$A6&:6O2SD[!#C9~!#C9&V!#C95Y!#C95\!#C95_!#C95bQ5iQ!$Ii~!$IivSD\!w2~!w2~5!#d}O!#G'VL!$6Z55TO2O3SD]!#GAG!sc%D]QC!,`V%!$CO,!$kCG1H!-iI$3gO2SD^!#GC$5TO2SD_!#m8'D_!#RO$1IQD^!sQ&`!#e@%!$k?+!,zg~!,zg~!,zg/!#B,C9!#B,~!#B,Z7!#B,17!#B,Q7!#B,'7!#B,'7!#B,-7!&a_-Da!&/Q$Db!1nN-O2SDceQ!s&'8PQC~QD1QD3QDXg04=@SDd!%{k~!%{k,!~k~!~k%!#i<B!~m:!%{>E!1eU-!%%X@BaQ1f!%{3~!%{3~!%{38!}5?Da!1R;8O2SDeeQ!s&'!z6,4QDWQDd!%r4~!%r4,!z1~!z1a!%q_D!z1NeQ1f!%qT~!%qT~!%qT8!z1B!1O-7O2SDfeQ!s&'!z1,5QDVQ!#EW2[!#EW'D[Q!#AC~!#AC~!#AC~!#AC=Z!#AC$g!#ACNg!#AC^!#A9'ZO2SDh!#A9+!$2f$Q!#A-~!#A-~!#A-ZDb!1C]-O2SDieQ!s&'!{_,6QDU!{_+!#AL$Q!1C2%:6fs!{`~!{`~!{`m!1j#C!{]%l!zx+!-DbR<o!zf&<n!zf%!-DV~!-DV~!-DVA!#>^AxO2SDj!1&--O2SDkeQ!s&'!zp,7QDT!#7Q3k!#7Q~!#7Q~!#7Q~!#7Q9C_!#7;MC_!#7;gjO2SDl!#7;+l!#7;~!#7;~!#7;dj!{I0meQ!s&'!{I,8QDSQDd!%r%~!%r%,!#G#~!#G#_!%qTD!#G#MlQ1f!%qI~!%qI~!%qI8!#G#BA!#G#9neQ!s&'!z1,9QDR!#>F3!0x7$=dfs!0km&dO2SDo!zT~!zT~!zTR!$Fm@GQ!'a9'=iO2SDp!$@%B1!%68+=i!2<,~!2<,~!2<,/Dq!#DG~!#DG~!#DGeu!#DGGtQDp!#DGYw!#DG&v!yF$!#DG~!#DG~!#DGZDj!0gD-O2SDreQ!s&'!#4f+:QDQ!#D<3^!#Tg~!#Tg~!#Tg~!#TgI]!#Tg$s!#TgNs!#DRg]O2SDt!#DR+t!#DR~!#DR~!#DRd]!#DR/ueQ!s&'!{_,;QDPQDd!&#,~!&#,,!#DR~!#DR_!%~XD!#DRMpQ1f!%~M~!%~M~!%~M8!#DRBJ!#DR9veQ!s&'!z1,<QDO!#DR3!0]c$=dfsQDoQ!#>Q~!#>Q~!#>Qf!1EwB!#6'$=^!#>Q[=!%57%Q=`!#>Q~!#>Q~!#>Qb!0K8,O2SDweQ!s&'!ze,=QDN!#>Q3S!#>Q~!#>Q~!#>Q~!#>QIR!#>Q$x!#>QNx!#>QgRO2SDy!#>Q+y!#>Q~!#>Q~!#>QdR!#>Q/zeQ!s&'!{_,>QDM!#7F4V!#7F~!#7F~!#7Fr!0v?B!zx%><!#7F[>?!zf&>>!#7F~!#7F~!#7FcU!#7F/{eQ!s&'!ze,?QDL!#7F2!%u@$!#l/~!#l/~!#l/~!#l/60!#70G!%oP$!#6}XCO!$[K%P!#6k~!#6k~!#6k^!%Xl$!#6k'|eQ!s&'!{+,@QDK!#?L3N!{+~!{+~!{+~!{+=!'SP'!#7<FBM!#?6gMO2SD}!#?6+}!#?6~!#?6~!#?6dM!{I0~eQ!s&'!{I,AQDJ!{I3CW!#7O~!#7O~!#7O~!#7O:\!#7OHb!#7O]!$4X%Ci!#7O~!#7O~!#7O_>!{+/E0eQ!s&'!{+,BQDI!#?U3x!{+~!{+~!{+~!{+>3!{+Iq!{+^!&J9%Cx!{+~!{+~!{+b:!{+01eQ!s&'!{+,CQDHQDd!&VT~!&VT,!#fm~!#fm_!&V#D!#fmMtQ1f!&Ut~!&Ut~!&Ut8!#fmB]!#fm8E2eQ!s&'!z1,DQDG!#F`3h!#_-~!#_-~!#_-~!#_-IgO2O3SE3!#FvME3!#FvggO2SE4!#Fv'E4!#Fv~!#Fv~!#Fvdg!#6j/5eQ!s&'!{_,EQDF!#_-4]!$LB~!$LB~!$LBr!/isB!zx%?F!$LB[?I!zf&?H!$LB~!$LB~!$LB_Dj!/-h-O2SE6eQ!s&'?g!ze%!/-3Lg04>`SE7!t;&Da!$}W%D2QDYO3SE8O3SE9eQE9Q6AQ7;!$}L$E:QE8O2Q2JQE:g04?fSE;Q1Og04@mSE!&IN$!s%U9NO1SE!<=4AO1O1SE>Q7JQ3?Q3=Q3K!s/RGQ3=!$oj0SE?Q3?Q1?Q@PO1Q<PQ@PQ8}O2!s<6!3:0'E@!sD/!s41!sR&z!sh79>!s<8B!s<1!sv79G!s`8K!s`FO!s`8=O2SEA!sc0A!sM6T!t/F\!t/8h!+`_$!s<&O!/1fESEBg04BASECQ2cQ@RQAVQ7!~]$3?!$v\~!$v\Q8!$v\18!$v\BO2QC{O5O7Q!|c%DdQEDg04CMp,2fxQ1OQE<QE>QE?QEB!uo&C{p+06;!uq~!uqV9!uq29!uqCSEEQ8U!$yP+9!$yP'9!$yP'9!$yP-!8HQ$4Q8WQ!9:3&6:Q2fg04DXQ8yQ2jO1SEFQ3?!|v$[!&Ue$!s4&yQ2t!s4+@!sK-51!sK,[Q52!s403!s404!s405!s4+9WQ2Fg04EaSEGQ9>Q8vQ9G!0IA%SEH!{l%@PQ93!s/'h!so'vQ9h!}&$!s@'VQ2FQEGQ9=QEHO2!s?,=!sY'wQ@G!4Xx$EI!t^,8b!tl/8c!s40d!s4,|!sv'@!s/&@G!s/'H!t939!t-'@!t7+x!s8'J!s/'K!t6-o!tD0p!w7,M!s/'NQ3G!~V%3!s$aSEJQ3?g04FiSEKg04GoSEL!+@W%56!vE$N!vE$!+G=$EKQ!sE&>!sE'M!sE89Q56QEI!/#t$EK!tx'SEMQE!v7$!+]j2!5r:R!s%-!7c]%!s$DSENO1SEO!+^|7!s=797!s=98!s=99!s=9:!s=9;!s=/!+^k'!+^Z'!+^I'ATQ!+LH4!vM%EN!uM%P!+LU<!sB750!s=9!sT:2!s=93!s=94!s=95!s=96!s=88\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!+fb:!s$c!t>$uQ9a!s/&Ax!s/'{!sA'f!s/&B1!s/'4!sA'_!s8';!s/'?!s/'BQ3GQAu!#5>+Q!tG5!%Wl$AuO2SERQ!+PG$!t@%9!+jf%!s=0_!s=&GQER!s~%QEQ!sn&C~Q@PO2SESQ67!s4%QDEQ9h!sn&!s=/DQ9\!s=6C!4lA+!sB4@Q9T!s=6>Q9=!s=6=!s=9<Q9O!s=6;!tF>:Q9K!s=69Q9G!s=68!sp>7Q9B!s=66Q9>!s=65Q8z!s=64!t/>3!sB>2Q8}O!x$%S!#=:G9SETQ?j!#QO&AQ7Rg04I5SEUQ7;!/T>$2SEVQ67Q!s9,QE!/Se%EW!#P@%Vg04J>!#Fo+7J!#Fr%!#Ii4EE!#G]%SEXQ!/UJ&8QEWO3dQ7Kg04K?SEYQ16f0O1Q16f1O1Q!/CZ%6f2O1f1f!;JK&yQC@f3f2O2!s/%!3c%$EZ!'Dv%!sI+!,M~$!s/$0O2!sc&6f3O1!sA$!4\i&E[QEZ!sB&4O1!t$$!sB&g04K]f2!tJ%f0n20!%b7&12!s-%0i3V2b!%d^$Vi3W2b!0SK$WpB012PSE\Q!uM4E[pB113V!s+$WpB1!sO$]f0Q1<Q2eQ2sQ2cO1SE^!$jq%2c!w8%!uM$!sK%!uO$Q1<QE^O2O3d!2;K%vf6f5f4f3f2Q:4QE:QE8!s+$!#Up&!%E~$<!%E~~!%E~Z:!sF,N!s6+!%E~M:!#KT':!#KT':!#KT-!7CP$!%E~%E_f0O3i3X1l!ww$Xf1QE;!{37XO7f0O6O!5yi,1Yg04LASE`QE_g04MFQETO1SEa!zc$1YQ3<!%j'%!=@V$4NJg04ORQ@Rg04PZO2QE!,#/$3KO3SEb!/L'%2q!7|S%Ec!/XP%!7E25!tM%Q]SEd!%i0%;QE_QETO4!58f:!7HT%6!7HT&!s@%f0Q!/MA$!u;$Ra!u;&eO2O1g04ScSEfQE_!s_$g04Tj!sG&gO!7[b$O!%wG%!{R$2O!71q,1YQE`!z'&=!z'~!z'\;!z'2;!z'R;!z'+;!z'+;!z'/;!z'0hQ!y10!x^+!xU+?!xU8Q!xP+<QEh!xP@=!xP&<!xP:hQ!xF%QEfQEh!sy&!x79Q!5?XN!8o5%6!8o5$SEi!5?[c!8o8^6!8o8'6!8o8L6!8o8D6A!}L%j!wi1O!,0+5!vb$!5?^0!{w2?!{w~!{w\=!{w2=!{wR=!{w+=!{w+=!{w/=!{w0k!{w=!w'3!{n0>QEk!{n5Ei!{W5k!{W/k!sb&!{W3!w^0@!w^~!w^\>!w^2>!w^R>!w^+>!w^+>!w^/>!w^0lQEaf1!w^5!{o+B!#4WA?QEl!#4W?!7SJ%6?!#4W0!/aq&El!w~/l!sy&!w~1!#4OO!8s[%6!8s[$SEm!#4Oc!8s^^6A!#4O'!8s^L6!8s^D6E!#4O$n!#4OW!{i+B!{i~!{i\@!{i2@!{iR@!{i+@!{i+@!{i/@!{i-QEaf3!{f52qf6f1O2Q!w$3!{c0!,Ig&C!ve~!ve\A!ve2A!veRA!ve+A!ve+A!ve/A!#3P/o!#7M5m!~M+4!~M'o!~M/o!vc%!~M3!wR57!wR$!{`%F!#4@AC!w[&D!w[~!w[\B!w[2B!w[RB!w[+B!w[+B!w[/B!w[0p!#7A?D!#6%%C!#7A0!/q5&Ep!wr/p!sP%!wr0!#7?O!8{V%6!8{V$SEq!#7?c!8{Y^6!8{Y'6!8{YL6!8{YD6!8{Y\!{Z29!{Z-H!{ZBF!{Z&G!{Z~!{Z\E!{Z2E!{ZRE!{Z+E!{Z+E!{Z/E!{Z0r!#475q!{C+8!{C'r!{C/r!vc%!{C1!w#/!#Y@&H!w#~!w#\F!w#2F!w#RF!w#+F!w#+F!w#/F!w#0s!#3[?H!~E&G!#3[09!w>'s!w>/s!sP%!w>-!#3YO!9$I%6!9$I$SEt!#3Yc!9$L^6!9$L'6!9$LL6!9$LD6!9$L\!z~+I!z~&J!z~~!z~\H!z~2H!z~RH!z~+H!z~+H!z~/H!#Cw/!~|4t!zd+<!zd&!vK%K!vK~!vK\I!vK2I!vKRI!vK+I!vK+I!vK/I!~K0u!}e/u!yY%!}e0!}P9L!}P&K!}P&v!w%+=Q2s!$1~%wg04UmSExQ!s%$!sV%B{g04VoSEyQ56Q3pQ4!5WR$SEzO2SE{O3QCYQ!sD+3~!sD&|O2SE}O3QCm!sD,43!sD&~O2SF0!u,+SF1!&Z:'!xy0!tv2!xy+L!xy~!xy\J!xy2J!xyRJ!xy+J!xy+J!xy/J!xy/F2QEF!xy'F2!wt%EM!xyD!7qj%6L!#8_0>QEwQ!xi/LQB{Q!xN+!x8&!wz-!#5U$ef0O1QF1QE\Q!#pR'kQE!&Bp&2j!#pJ2k!#pJ+w!#pJ/!#BI&^!sM$jQ2dg04WlSF3!s7%O2dO3SF4QEwO3Q:4Q1=QEw!sY$!u`9!94F%6!94F$SF!uc,@f0!ub0N!ub;SF!9iD$O4i3Y1bpB013Yf1Q2kf0O6!tG;!6I^%6M!w%1?!v8$!tE-M!w%Bg04XOSF7!#<pL!7s>%6!7s>h6!7s>^6!7s>'6!7s>L6!7s>D6!7s>WSF8f@QF7!v`DP!v`&O!x&1AQ!><:'!vqaN!vq0o!se+fAO3SF9!v4,2qfA!=`$%u!vL/!s>%yO2Q2z!s>5}O2Q2~!s>432O2!wf3N!wf+N!wfA!sh%!=ZT%!wm%N!wm,!sJ/9O2Q3:O3!x#02qfC!#MR,R!x,ASF:O2SF;!x3/QF6Q?l!wx0!~'/Q2kQ!}^+!wbYQF6!}G$!wc&!s`,QF!;zG%!wq/@!up2@!wn:@!wn:@!wn:@!wn8!9@a'6M!wnD@!wn2M!wn6@!wn=B!wn-!9A$Gf0!$_K&!$_?-!$_W-!$_Kfl!$_K5o!$_K432!$_K435!$_K&!-{I+38!$_K&!-{I%Q!$_KA!'5exDQ1yQ1KQ4:O1SF<O2Q;!-WY-BO!'5HQF<!x+$1H!09#%O!&z_/!+;H,gO!/Kn~!/Kn~!/Kn+!ui'!uK$O2Q1b!,d9%!~YU!#=$-O!#=$&SF=!#='&SF>!#>M+?!#7j-!#3,-?O3SF@QF;O2g04XiSFA!tXS!=zR69ROM_local!9-M'QF>!tS$QBxQF0Q!t6~=!t6%CWQE}!t6}!w>$!uH&wQE{p!-D#&K!#3b~!#3b&m!#3b430!#3b53!#3b56!#3b59!#3bP!#3%?!'xW'!#32'5>O1SFBO2O3SFC!%DX1!$k~C!&[V%FBO2SFDQCOO!$s`~!$s`~!$s`:Q:4Q6>Q56Q6>!$n`%Bw!5jd'!7K++\O2SFE!#?F%P!y~~!y~~!y~m!%Je$!z++A;O3SFF!ynOCP!&bI%!vw$G!yn~!yn~!yn?7QQ1@QE{O2g04Z@SFHQ56QEzO2O6OF!#4\~!#4\~!#4\o!#4>%\!yNOFDQCh!#44~!#44~!#44NCW!#44+!#4#~!#4#~!#4#ubQ;xQ!#3qQiQ!#3g~!#3g~!#3gE}O2Q!#3b%|O2SFI!#3e~!#3e~!#3ez3!#3eRw!#@s~!#@s~!#@sOx!#3e~!#3e~!#3e~!%Kv$!#3eQx!#3e~!#3e~!#3eEF0!#3e+~O2SFJO6OFQ?lQF@QF;Q?l!7l%$QF?!%kv%Ez!9by,!s=$x!sd&5SFK!s@0!%[~$E|O5SFL!-9z$FMO2g04[PSFNQF>!#HK$B9QB:QEzQF0QFNQF=!s=,>QEzQE}g04\jSFO!#P$$!sD'Ezf0Q7KO6f0QFIQ7KO:f0QFJ!s0$!u:$KQFMQFO!t8,:QE~!s[&!sG$LQ5iQ!tY/>!sJ$|!tY$O!tY,>QE|!t;-!t1&!'Dq&!<2%&QF?Q3?Q7SQ6!8W\&!tu$!$fc$!s=0:QE~!s=6>QE|!$fz$7!$fz,eQF@e!t~$9QF:g04^D!#S{++06PfAQ!>vTU!>v6'3EQ!>u92SFPQ7[!#ck-!t7$!#ap0!s9$!>9_,!>}V$QF3!s7-!#q[%QO!=7N7!se+3y!s`,3y!s[$!=2n5!sU+4!t7-41!sU+!==U%p!5hc$f9Q7KO8g04_^SFR!#hd'FQQ3<eSFSO2SFT!#y=/P!#y=~!#y=ZN!#y=1N!#y=QN!#y='N!#y='N!#y=-N!#y=,g04`<SFUQEJQF!6a>$1Q2uf=QFS!1]f%=Q2uO2O6!w`&FT!#i_$!w$+B!xB'4!xB-4!xw&V!wB%WO2SFX!wB0Q!wB~!wB\O!wB2O!wBRO!wB+O!wB+O!wB/O!$-y-!w=&W!w='sQ!2ir$1JQ=8Q1I!tc-!t]+!#k@%1SFYf>QFW!wk+FY!wk/XQFY!wk/C!wk&2x!wk,2x!wk&Z!wk%[O2SF\!wk0R!wk~!wk\P!wk2P!wkRP!wk+P!wk+P!wk/P!wk6[!wk'zf?QF[!|&,z!w=/\!#rK$!w=+D!w='|!w=-|!w=&]!w=%^O2SF_!w=0S!w=~!w=\Q!w=2Q!w=RQ!w=+Q!w=+Q!w=/Q!w=6^!w='~f@QF^!w=,~!w=/_!#vJ$!w=+E!#4A&!#9-,3!#::&`!w=%aO2SFb!w=0T!w=~!w=\R!w=2R!w=RR!w=+R!w=+R!w=/R!w=6a!#4A+:5Q1!?P`/!#4K0R!#4K'R!#4K&!3L;$1SFcfAQFa!#4P+c!wz/bQFc!wz/F!wz'8!wz-8!wz&d!wz%eO2SFf!wz0U!wz~!wz\S!wz2S!wzRS!wz+S!wz+S!wz/S!wz6e!wz&3:fBQFe!w=+3:!w=/f!#~7$!1Xg,fG!$$M9G!$$M+SFg!sA3!$$P&SFh!sA232O2SFi!$$V2!7N>'6!7N>3SFjO1O3SFk!sq35O2SFl!$$_+TO1O1SFmO3SFn!sS3!$$e&SFo!$$h2I!$$h,!7No5SFpO2SFqO2SFrO2SFsO2SFtO2f5Q?lQFgQFtf!vT$FhQFsf2!s1$kQFr!$9?%!|7ETO!/0,,O!vA$uO2SFv!8qO$FwO1!so$JQ1=!$om$!v[/!:9L'6!:9L5SFxO!2Z=$!4K/&Fv!zK$!ut%s!$<R$!sJ&2Mg04a@SF!'o]$!$CF$sQFvQFj!$<c%1=!v:%Q2!u}$z!#VFB!#V4-!#VR4!#VF>g04a]!vU@c!vU+c!#3f&SF{!vR&|Q1HQ1cQF{O2Q6!1m<%!wOCe!sx+e!#4`0!$%f+000SF}!#X3'34Q5iQ6Nf4!5ZK/F~Q6xf5!5ZK$G0!#XK%7!sR&<!sR0G1Q72f=!sR&2!#XO%:!sR&B!sR13Q6~fC!sR&4!#Y7%=!sR&G!sR15Q78fH!sR&!#Y;&@!sR&L!sR17Q75fM!sR&8!#YS%1!'x%7!/E}'1Q;sO4SG9!#zQQ!4\4%9!&GZ&lQA6O3O3SG:O3SG;Q<0!sS'!sG$A6Q>lO3SG<Q<7O!#`tH!s+$!/;e%!uA,2!21Y$Jf0!xh$;!+{D$!yP%G=O2Q1JQ5r!%8b$!#[,$!s+$!/;;%f!3B&%7!;+1'!s0$!|~,3SG!#ZM$!#[U$?!#Y]+2!#Yo->!s8,!#[a%_!s8-!#ZY$\!s8-!#[1$W!s8-!#[U}!s+$AO8QFwQ:9QFvQ2G!~C}QF|Q!|\4!|K$Q!|D1!|3$Q!|+1!{s$Q!{l1!{[$Q!{T1!{C$Q!{<$p!,\N'!{B&!0}63?YO!45l9dQ=vO!45aC!2x#53Q!4h;%G?!$8GB!|O@G<Q!33k-SG@!$8t+!,`M[!+&''SGA!suC!3XH-!sH9!4h<a!3N<$A6!ta+B!+J5eG;!%|aGG;Q7FQ!4h&,!0-x`!/\B41HQ5rQ=<O2SGCQ<D!$9_%25!,$c$Hf2Q2:O!$ul%?0!44F&>9!2%-$!+&@&!44Q$JQ?1Q1If6f7!#;@%G!/Av%GD!44Yjp,!/]5&!#5H:p+06Xp+06Yp+06hp+06np+070!/IF/!#5^~!#5^~13AO3O6QFif1!#gL%nQFq!#C]+!#Z1$FuO2SGEO1SGF!#C,1!#Eo$!:Tp%!#Bd0uQ!#Bd2!#C]%JQ1i!#C`+O2!#Cb-!sm'2MQ!#C&2u!sc3T!sc-!s2%!#C4~!#7o~!#7o6Q!#@,;!#?uJG:!#?N+!s+&:QA6O3Q>l!#?KeG=!wW&=<f2O!:'X+!}'2Q!#>p~!#>p~!#>p5GEQ>rQFu!#>m~!#>m~!#>mD!/oG,!#=bD!#=5D!#<`D!#<>D!#;ia!3G?$G:!#;iH:Q7FQ!3G+5!#;gh!#;\$!4|3$AA!4{z&!3F8%JQ>nQ1If5!5]s$SG!/Tb%GG!3F5D!#;/r!#;&%!u[%!}p~!}p~!}p/!#[I+GFQFmO3eQFlf4!#;9%oQFp!%-1$3LfAf1g04bNf1QFPQ3JQ7Kf0O5O2i3Z2Hr!xL$Z!xL$0!+AB-i3[3A!6rU$3[i3\3A!6o$$3\i3]3A!6s1$3]i3^3A!6o/$3^i3_2A!yd$3_i3`2A!sK%`!sx'a4Hsp!3&`$a!#|k%!%#7$F8O2ei3b3Hms!sE$!3,U$vi3c4__rc!s:$c!ty$bi3d4Hinv!s4$d!,L8$n211100001012!s/$0!$sG$vi3e3Hf!u\%e!sSEf2H!{\$3f!sRC!s+$2!sL'0!sL-123000i3g1e!u-$gi3h5Hacc!uQ%hi3i4Hac!uK%ii3j4Hsok!s4$ji3k3Hf!3,o$ki3l3Hv!s3%li3m5Hpin!sk%mi3n4Hsc!w?%ni3o3Hs!sx%o!th$w!s+$!v=Cd!s+$x!sLBx!s+${!sLB{!s+$|!sLB|i3p3H!395%p!v]7!sS,3p!sY$}!sLA2}!s+$c!sLB!yT$2~!sLB~!tF$2!tfB2!s+$3!sLB3i3q2H!5m8$q!sRBq!s+$4!sLB4!tr$b!u:B!$tF$5!srB!3Ws$7!sLB!u4%8!sLB!3?=$9!sLB9!tl$a!y7Ba!sR$:!sL?213:i3r3AMS!s3$ri3s3AMW!s3$si3t3AMP!s3$ti3u3AM!2h~$ui3v3AMZ!s3$vi3w2A!sL%wi3x3AP!t$%xi3y3C!6lY%yi3z3C8!s@%z!s+%i3{4C17!#5c${i3|4C1!sH&|i3}4C10!6oT$}!s+-x!t7'~2_!0Xt$!z$%v!vR+0!vR8:!s+$u!sLHt!wFB!sL%s!sLHr!sL?2!sL'~i403SSZpB0140!t#Ci413SS!ut$41!sSE23SSP!sS$2!sSE33SSW!sS$3!sSE43SSS!sS$4!sSE52TB!sR$5!sRE63RTC!sS$6!sS=i472S!zP$47i484Hfl2!sZ$8i494SL1!|6$4!|\+1!xb4i4:4Hfl1!sN$:i4;4SL1!}:$4;!y@A4:i4<4SL1!~6$4<!t2=!sT'=4SL16!s4$=!uwA4:i4>4SL15!s4$>!sTE?4SL14!s4$?!tX+!sT<@4SL!#9-$4@!sTEA4SL!3Kz$4A!tXEB4SL!3L_$4B!t&EC4SL!3MD$4C!t&ED3SL!xA%D!t%EE3SL!x8%E!sSEF3SL!x7%F!tUEG3SL!x6%G!sSEH3SL!x5%H!sSEI3SL!x4%I!sSEJ3SL!x3%J!sSEK3SL!x2%K!v+EL3SL!x1%L!t$EM3SL!s3%M!sSEN2SL!s2$N!sRB!x$%!#:Z'0!#7T8~i4O2M!#63$O!sxA3:i4P2M!#62$P!sREQ2M!#61$Q!sRER2M!#60$R!sRES2M!#6/$S!sRET2MF!sR$T!sREU3Hfl!sS$U!sSEV3Hfs!sS$V!sSEW2Hz!sR$W!yP?2!sR$X3P3!yP%Xi4Y3P3!x<%Y!x6B:i4Z2P!s_%Z!z^A3:i4[3P2!}d%[i4\3P2!}D%\!uBE]3P2!}D%]!sSE^3P2!}D%^!tbE_3P2!}D%_!t$E`3P2!ud%`!sSEa3P2!ve%a!tUEb3P!#;<%b!sSEc3P!#;3%c!sSEd2P!t#%d!u%Ee2P!#3s$e!sRC!sF?!yi%f3AMBpB214fi4g3Kh!zw%gi4h3Kw!s3%h!yvEi3Kwr!sS$i!sSEj3Kin!sS$j!sSEk3Kh!}0%k!sSEl3Kp!sS%l!sSEm3Kw!sS%m!vFEn5Vwr!9o0$4ni4o3Vti!s3$oi4p6Vinlen!s6$pi4q3Va!sC%qi4r3Vn!s3%ri4s3Vhw!s3$si4t3Vih!s3$ti4u3V!#VP$4ui4v3Vsl!s3$vi4w5Vlo!#S}$4wi4x4V!#Sb%4xi4y7Vhshift!s7$yi4z6Vhmas!sU%zi4{3Vh!sq%{i4|3Vh!sa%|i4}6Vw!sP+}i4~3Vp!sP%~i504VwszpB2150i513Vw!sA$51i523Vw!sk$5!%eOLfEQ2ef!:C#efCO;SGH!t5$!%B|Sf!:B|$f!:By5SG!?Ct/!%By&!sQ$1SG!=ia%!%By6f!:By%SGK!%9&@O!%By1O!5KV$!v^L!%J>$c!$?L&<Q2cO2dO3Q1=!vy,!sU&1QF4!s>$!%CA-!vU6!$9]&1QFQ!$<961QFZ!%=`61QF]!%=`61QF`O2QGI!s>5VO2Q!vf'!s>/d!%=&,!&9r+Q!$[9$FQ!s/'V!s/'Z!s/']!s/'`!s/&!$Bf%A!$Bf,A!v@%!sF0D!sF-D!sF6F!sF-F!sF/FdQ3H!$A<5!&;T$Q!xnVi534Lil0!|\$3i544Lai!s4%4i554Ln!s4&5i563L!}r%56i573L!}:&7i583LIN!s3$8i595Lstrm!s5$9i5:3LHD!s3$:i5;3LPV!s3$;i5<2LW!s2$<i5=2LS!s2$=i5>3Lsp!s3$>i5?3HslpB015?i5@2HL!s2$@i5A2HK!s2$Ai5B2HW!s2$Bi5C3HRI!s3$!1/q$T!ub$Oi5D4regs!s@$Do").
Qed.

Local Abbreviation RI_updW := (FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (FillWin6aA.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

(** __asan_memcpy(window, window + ws, n), the slide's copy, with sp at the frame base: memcpy's write, and the runtime's
    window below the frame (its shadow zero before and after), nothing else *)
Lemma slide_copyA : forall regs m s n,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSC regs ->
  getr regs 1 = zw (addr! (AddrA.f_fill_window + 0x1e0)) -> getr regs 10 = zw W -> getr regs 11 = zw (W + ws) ->
  getr regs 12 = zw n -> 0 <= n <= ws ->
  let w' := arr_blit (ds_window s) 0 (ds_window s) ws n in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x1e0)) : word) m' s6a_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ FWX m' /\ LREGSC R
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s n HRI HW HK HX HL H1 H10 H11 H12 Hn w'. open_fw. open_wf HW.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM).
  unfold mapped, FW_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & _ & SSK & WW & _).
  unfold FW_STK in SSK.
  destruct Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat.
  set (bs := fbytes (arr_get (ds_window s)) ws (Z.to_nat n)).
  assert (Hrd : rdn s6a_segs m (zw (W + ws)) (Z.to_nat n) = Some bs).
  { subst bs. apply (cells_rdn s6a_segs m W (2 * ws)); try lia. exact Hwin. }
  assert (Hlen : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (AMEMCPY RNG m regs W (W + ws) (Z.to_nat n) bs (zw (addr! (AddrA.f_fill_window + 0x1e0))) (sp - 320) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MW; lia)
              ltac:(intros Hp; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]|];
                        split;
                        [ apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) ltac:(unfold AM_STK; exact HSW)
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia)
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite (proj1 HL); f_equal; lia) H10 H11 ltac:(rewrite Z2Nat.id by lia; exact H12)
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hp; split; eapply fwf_wsr_sub; [exact FWw | lia | lia | lia | exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memcpy) with ((waddr! AddrA.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  (* the window's write misses the runtime window's shadow, which is zero after too: only the runtime window changed *)
  assert (AGW : agree_out [(W, Z.of_nat (length bs))] m (wbytes m (zw W) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw W) bs) (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia]. intros x [Hx|[]]. pose proof HAM as (_ & AMW & _). unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  assert (Hag' : agree_out [(sp - 4416, 4096)] (wbytes m (zw W) bs) m').
  { replace (sp - 4416) with (sp - 320 - 4096) by lia. apply (stk_out_tighten _ _ (sp - 320) 4096 Hag HSW0 HSW'); lia. }
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_blit; exact Kwl).
  assert (HRIW : RI (wbytes m (zw W) bs) (set_window s w')).
  { eapply (RI_updW m _ s w' 0 n HRI ltac:(unfold FillWin6aA.CSTL; tauto)).
    - replace (W + 0) with W by lia. replace (n - 0) with (Z.of_nat (length bs)) by lia.
      apply memcpy_agree_out; lia.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6a_segs m W (2 * ws) (arr_get (ds_window s)) 0 bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      replace (W + 0) with W in Hc by lia.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_blit. unfold arr_inb. rewrite Kwl, Hlen.
      destruct (Z.leb_spec 0 i), (Z.ltb_spec i (0 + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (0 + Z.max 0 n)),
        (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth; [f_equal; lia | lia |].
      intros j Hj. apply (wf_wb _ _ _ HW). lia. }
  split.
  { apply (RI_below _ m' _ HRIW ltac:(apply FillWin6aA.CSTL_set_window; [unfold FillWin6aA.CSTL; tauto | exact Hl'])).
    - unfold FW_STK. replace (4416 - 320) with 4096 by lia. exact Hag'.
    - intros x Hx.
      destruct (Z_lt_dec (bv_unsigned x) (sp - 4416)) as [L|L];
        [| destruct (Z_lt_dec (bv_unsigned x) (sp - 320)) as [L2|L2]].
      + rewrite (Hag' x) by (cbn; lia). exact Hx.
      + apply HGR'. apply MF. lia.
      + rewrite (Hag' x) by (cbn; lia). exact Hx. }
  split; [apply FillWin6aA.CSTL_set_window; [unfold FillWin6aA.CSTL; tauto | exact Hl']|].
  split.
  { eapply (FillWin6aA.FWX_agree S sp _ _ _); [ | exact Hag' | intros x Hx [Hin|[]]; lia | lia].
    apply FWX_write_other; [exact HX | lia | lia | lia]. }
  split; [eapply FillWin6aA.LREGSC_via; [exact HL | exact Hfr | reflexivity] | exact Hfr].
Qed.

Local Abbreviation slide_fields := (FillWin6aA.slide_fields ds).
Local Abbreviation RI_match_start := (FillWin6aA.RI_match_start mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_strstart := (FillWin6aA.RI_strstart mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_block_start := (FillWin6aA.RI_block_start mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Definition SL2RDS : list (option expr) :=
  [RVal (EAdd (EVar 32) (ELit 176)); RVal (ELit 0); RVal (EVar 41);
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EVar 32) (ELit 152)); RVal (EVar 42); RVal (ELit 0);
   RVal (EAdd (EVar 32) (ELit 120)); RVal (EAdd (EVar 32) (ELit 112));
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880)); RVal (EVar 43);
   RVal (EShr (EAdd (EVar 32) (ELit 5932)) 3); RVal (ELit 0); RVal (EVar 44); RVal (EAdd (EVar 32) (ELit 132));
   RVal (EAdd (EShr (EAdd (EVar 32) (ELit 80)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0); RVal (EVar 39);
   RVal (EShr (EAdd (EVar 32) (ELit 120)) 3); RVal (ELit 0); RVal (EVar 40); RVal (EVar 36)].

Local Ltac run_sl2 s1 dirs :=
  let pins := eval vm_compute in (LPC ++ [(22, EVar 39)]) in
  let rdv := eval vm_compute in SL2RDS in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 70%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 64);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_match_start s1; ds_strstart s1; ds_block_start s1 mod 2 ^ 64;
       ds_insert s1] NoVals
      (fam (ds_window s1) (ds_head s1) (ds_prev s1) (cs_input (ds_strm s1))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac sl2_fin RR KK E1 E2 HX HL H22 :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    rewrite ?E1, ?E2, ?(szwrap32_small (ds_strstart _ - _)) in Hms by lia;
    eexists R, _; split; [exact Hms|];
    split; [exact RR|]; split; [exact KK|];
    split; [repeat (apply FWX_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; lia
                                            | rewrite ?length_Z_to_le_bytes; lia ]); exact HX|];
    let A1 := fresh "A1" in let A30 := fresh "A30" in let A31 := fresh "A31" in let A10 := fresh "A10" in
    let A13 := fresh "A13" in let A12 := fresh "A12" in let A11 := fresh "A11" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (30%bv : reg) as A30; symex_reg HR (31%bv : reg) as A31;
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (13%bv : reg) as A13; symex_reg HR (12%bv : reg) as A12;
    symex_reg HR (11%bv : reg) as A11;
    split; [split; [eapply FillWin6aA.LREGSC_via; [exact HL | exact Hfr | reflexivity] | split; [exact A1 | split; [exact A30 | exact A31]]]|];
    split; [rewrite (Hfr 22%bv eq_refl); exact H22|];
    split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A13; change (2 ^ 1) with 2; f_equal; lia|];
    split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|];
    split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|];
    fr_weak Hfr
  end.

(** the field updates after the copy: match_start, strstart, block_start -= ws, insert clipped to strstart; then the
    head loop's start (a0 = a3 = head + 2 hs - 2, a2 = hs, a1 = ws) *)
Lemma sl2A : forall regs m s1,
  RI m s1 -> CSTL s1 -> FWX m -> LREGSC regs -> getr regs 22 = zw ws ->
  0 <= ds_match_start s1 < 2 ^ 32 -> ws <= ds_strstart s1 <= 2 * ws -> 0 <= ds_insert s1 <= ds_strstart s1 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x1e0)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x2b4)) : word) m' s6a_rom)
    /\ RI m' (slide_fields s1) /\ CSTL (slide_fields s1) /\ FWX m' /\ LREGSA R /\ getr R 22 = zw ws
    /\ getr R 10 = zw (HD + 2 * hs + -2) /\ getr R 13 = zw (HD + 2 * hs + -2) /\ getr R 12 = zw hs
    /\ getr R 11 = zw ws
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof.
  intros regs m s1 HRI HK HX HL H22 Hmsr Hstr Hins. open_fw.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HUB as HUB'. destruct HUB' as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof HL as (P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27).
  open_ri HRI. open_fwx HX. apart 0%nat 1%nat.
  cellS Hz dsl_match_start C176. cellS Hz dsl_block_start C152. cellS Hz dsl_strstart C172.
  cellS Hz dsl_insert C5932. cellS Hz dsl_hash_size C132. cellS Hz dsl_head C120. cellS Hz dsl_w_size C80.
  rewrite Khs in C132. rewrite Kws in C80.
  unfold cell in C176, C152, C172, C5932, C132, C120, C80.
  pose proof (Z.mod_pos_bound (ds_block_start s1) (2 ^ 64) ltac:(lia)) as BR.
  unfold FillWin6aA.slide_fields.
  set (s2 := set_match_start s1 (wrap32 (ds_match_start s1 - ws))).
  set (s3 := set_strstart s2 (ds_strstart s1 - ws)).
  set (s4 := set_block_start s3 (ds_block_start s1 - ws)).
  assert (E1 : Z_to_le_bytes 4 (szwrap 32 (ds_match_start s1 - ws)) = Z_to_le_bytes 4 (wrap32 (ds_match_start s1 - ws))).
  { apply Z_to_le_bytes_eqm. rewrite wrap32_mod. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32).
    rewrite szwrap_eqm, Z.mod_mod by lia. reflexivity. }
  assert (E2 : Z_to_le_bytes 8 (ds_block_start s1 mod 2 ^ 64 - ws) = Z_to_le_bytes 8 (ds_block_start s1 - ws)).
  { apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). rewrite Zminus_mod_idemp_l. reflexivity. }
  pose proof (RI_match_start m s1 (wrap32 (ds_match_start s1 - ws)) HRI HK) as Ra.
  pose proof (FillWin6aA.CSTL_match_start ds s1 (wrap32 (ds_match_start s1 - ws)) HK) as Ka.
  pose proof (RI_strstart _ _ (ds_strstart s1 - ws) Ra Ka) as Rb.
  pose proof (FillWin6aA.CSTL_strstart ds _ (ds_strstart s1 - ws) Ka) as Kb.
  pose proof (RI_block_start _ _ (ds_block_start s1 - ws) Rb Kb) as R4.
  pose proof (FillWin6aA.CSTL_block_start ds _ (ds_block_start s1 - ws) Kb) as K4.
  fold s2 s3 s4 in R4, K4. clear Ra Ka Rb Kb.
  clear HROM. fwa_hide.
  destruct (Z.ltb_spec (ds_strstart s1 - ws) (ds_insert s1)) as [Lt|Ge].
  - pose proof (RI_insert _ s4 (ds_strstart s1 - ws) R4 K4) as R5.
    pose proof (FillWin6aA.CSTL_insert ds s4 (ds_strstart s1 - ws) K4) as K5.
    Time run_sl2 s1 [false; false; false; false; false; false; false; false; false].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        29 accesses, 14 stack-region goals, 40 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    34: try symexF_acc. 33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc.
    30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc.
    26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc.
    22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
    18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
    14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    18: fo_sok_one. 17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one.
    14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one.
    10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
    6: fo_sok_one. 5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    40: symex_cbn; symex_auto. 39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto.
    36: symex_cbn; symex_auto. 35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto.
    32: symex_cbn; symex_auto. 31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto.
    28: symex_cbn; symex_auto. 27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (26 goals, the main goal included); the old sweep after them *)
    26: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
    fwa_unhide. sl2_fin R5 K5 E1 E2 HX HL H22.
  - Time run_sl2 s1 [false; false; false; false; true; false; false; false].
    (*                   (2) (proof only): run branches one element per sentence, last first (count        27 accesses, 13 stack-region goals, 39 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc.
    28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc.
    24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc.
    20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc.
    16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc.
    12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc.
    8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
    5: fo_sok_pre.
    17: fo_sok_one. 16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one.
    13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
    9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    39: symex_cbn; symex_auto. 38: symex_cbn; symex_auto. 37: symex_cbn; symex_auto. 36: symex_cbn; symex_auto.
    35: symex_cbn; symex_auto. 34: symex_cbn; symex_auto. 33: symex_cbn; symex_auto. 32: symex_cbn; symex_auto.
    31: symex_cbn; symex_auto. 30: symex_cbn; symex_auto. 29: symex_cbn; symex_auto. 28: symex_cbn; symex_auto.
    27: symex_cbn; symex_auto. 26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto. 22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (26 goals, the main goal included); the old sweep after them *)
    26: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    25: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    24: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    23: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    22: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    21: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    20: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    19: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    18: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    17: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.
    Time all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwaF_close3] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
    fwa_unhide. sl2_fin R4 K4 E1 E2 HX HL H22.
Qed.

End Walk.
End FXG.
