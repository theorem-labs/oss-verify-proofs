From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aFa () := KReplay.lz_vm "#%P\C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A:FillWin6aA2RI!u5m!s}&Model5fw_wf00C!v;x9ds_w_size!t-y<ds_hash!t1%!w@x4CSTL!t%y6LREGSAC56Stdlib6ZArith6BinInt1Z2l!vUz>ds_windo!wb~e=ds_high_waterC9!t2Z2E1!vQ'Mem5fp_sp!wUn6Segs6a8s6a_segs!#5M=Z02!xvzFW_STK!#4p15Logic3and00!y9<3pow!vyj4fp_S!uu@1!tU=add!tU_8DSLayout8dsl_SIZE!uKnW!|o>t!u+ip!|]&!v?=mul!{inPV!u-h6p_prev!tgnHD!tgkhead!tgj7fp_strm!tik!srdZ!yN'z!{Tq5fp_IN!tih5zp_in!#8hk6ZIface7arr_lenI!#3m>!#?ry8cs_input!t,y7ds!y/%!#C,w6wf_ws!#<4nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inle!v;~ws!#A972eq!~ro!tD4l!#Lj}!#>T$!~q~z!v7}pl!#6$|prev!zf}wmask!xD~_!t-$!#Cr;sub!w\}hs!t&~!x`~head!x`}h!x`}!#Vb'!t1q!u8/9!xF$hif!#@&y=!#Xu'!t2q!#4=2ins!}+}inser!v?z;!#CC$star!v=z7wf_loo!zb~looka!|t}5wf_sl!t&}m!yQz>ds_match_!xL~5wf_ih!u7y8!{b%_h!#8F}w!t&}t!#Fp}tota!#Fp|7wf_wrap!u6y7ds!t+q!#Si%3arr!#Gm9x00I!#POZ4LibA5ExecF7mstepsF00C8!u2[PropExec4mkstK!#r<C!#sQ,!uH-4True01!#g4t7s6a_rom!uVfget!#Td`SymEx2Expr2zw!#eu?3!#uY;4bool00!tV_9!tV%Tac6reg_in!w<n;!}+&F6aC3fwkK!u>A!#kLy9am_bounds!#vh[!t-$3D6U!s}+uA6ub_pre!#l2=6modulo!uLn7TrApi6a8ubt_win1!#tn~C!#]'i3zst!#wiyFWSA!t%y3FWL!uv_6MemRel6mapped!spf9!s7$_ou!vjz2LFC!#tV7notK!$&aB!}pz5slots!t&y8fl_list1!t,~ist2!xif4cell!wJ<3nat!$0<-!sE7!#x/<4landI!#<s<!#z@=div!#4,ySHW_RI!~7zSHW!t$n8RtCellsA9rt_c!s0$!t+j5AUB218Ck6aStmt<ck_tabs_shz0C;!t1h7ShadowA4!szv3shz!syj6StackA8stk!ut%!y/nDeflKitA6a4rw!#A3o!#:F0AM!v~k!#wm$A8amem_rng!s~r:HIGHMEM_LO!#|Eg>dsl!$2M-!#3q65proj1!t=h;dsl_scalars!swm!#l]$A!swh9dsl_prev!sunheadA!#~]g;z!v^j!sw'9zsl!#}5%!ueg?!wU,!$:A$!s{g<!yK$!#a]&!sxg=dsl!#`G,!syg:!up,!#Hgi9apart_get!swj:fw_regions!#OQ<prod01!t@j8fp_!u<$C4!#@5%9micromega;ZifyClasses;rew_iff_rev!#412Peano2l!siC5mkrelI!#BF?!#Or=of_nat!sF34Znat5Nat2Z6inj_ltK!#{p:1!tn69SatDivModCZ_div_nonneg!s,&!sWCmod!sW2!u4;>pow_pos!sNC:pow!sJ&!vG<:comparison!vN>7!sL%e!y^=list01I!uZ5:ZM!x-,!s|$!yv$!$Op=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKi!#I#3!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#\`A1!sxA=!sx0C!xo<4findC!#S';lengthI!#5h@0!#5hi5!#5e%!t;'5Lists7ListDef3nth!#Fbyhide!#hn8or!$XLz6hidde!#c9yK9fwf_fact!#A@\!#j|,3!#Hzm!#Mz%9s!s-$_of!uxn9CalleeF6a<win_shad_rngK!yh:6Forall02I!z~^6!#hS$8sidecon!{tb!st+c_deno!#@l_!#j=+3mkE!~B<3app!#:IA2!tUi6NoVals!#34i3fam!v=jF0'K!xqo5!st_!#pl,4expr0:!stp3!stp2!stp1!wLp1K!$m1?5Instr;branch_!sX$2!sXT6!#4ln!#5q$Sym6sh0_rd!#C[?2!#C=E8!sJF5!#A9H3!#B'D!t`G!smF!sIF7!#{Kd3rdnC!zzi2ed!#m|C1!$tU:?!s<26BvBase=bytes_le_to_Z!#5=h=symex_read_le!#]d78eq_ind_r!#LK;9mod_small!#Ln<div_mod!sG<=mod_pos!#zy$!sMAneg!sM25!y$$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!yx5!#S5-9and_morph!sOB6eq_iff!vi9!#Ta$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#U_DappK!#JX?!#Q//2!~|D5Psatz06!sOK!sxL4!~f>3Pol!#N{E!sp&5!sOK7!v8N1!sRN!#5%6!#7p+3!#66E7!#7LH!#RQE5!#LW75False!#T+7!sf24!#GtB1!#F~e9scs!#G#n=!tj%_of_rev!#]>73an!#`ja!t=,7pins_okI!#ASn0!#:Mjvv!u\i8vb_goal!$Fcl;Lmatch!$R`%b_range!t+x2wb!u+yp!u+~l2pb!xsj3vf!{Rj8f!xt'!|Iirg!su$!#TAe6!#l>$00K!srm!#53f7flat_ok!#T@<snd!t6f6sok!t5@fs!#6]i8!w{&!#\[g6acc_in!sqg<rng_acc_lit!#Gk_7!ua%F7accs_ok!srg8run_acc!$83y4fwCA!xMi;entry!%=c$!upg<symexF!#i]%!{Oe9sym!%?Q%1!#3>fs!uf$!$Pg]!ti8!#aNf3ru!%#N>N00C!$Q-?;bv_unsigned!sPA5bv_eq!#5Dfreg!|Ac!w_+_reg!#9_jchang!$Ev`!st-sr_pins!u\f5sr_i!#8Nginv!w?i4s_pc!snf9mem!#IMd!vF+_log!{+A4BvWf!$#}9x!#Idj:!$V;$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.

Local Ltac feed H :=
  repeat lazymatch type of H with
         | ?A -> ?B =>
             lazymatch type of A with Prop => idtac end;
             let h := fresh "h" in assert (h : A) by first [assumption | lia]; specialize (H h); clear h
         end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updW := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE
    in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
             repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden in H end;
             Z.div_mod_to_equations; lia) ].

Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

Local Ltac hw_close :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

Lemma hw_memsetA_h : forall regs m s off n (raw : Z),
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw raw -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + off) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw n -> 0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_fill (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) off n 0 in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw raw) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w') /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_window s w')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_mem_clob = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using AMEMSET HAM HD2 HF HFW HLFimg HSHW PV2 ROM_local.
  intros regs m s off n raw HRI HW HK H1 H2 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'.
  pose proof (FillWinF6aR.win_tight mem S sp p zp ds) as WT. feed WT.
  pose proof (FillWinF6aR.RI_callee mem S sp p zp ds ra regs0 ROM) as RIC. feed RIC.
  pose proof (FillWinF6aR.grows_win sp) as GW.
  open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM). unfold mapped, FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & _ & SSK & WW & _). unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in SSK.
  destruct Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat.
  assert (HSW : stk_shz0 s6a_segs m (sp - 288) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (AMEMSET RNG m regs (W + off) 0 n (zw raw) (sp - 288)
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
  replace (zw AddrAU.f___asan_memset) with ((waddr! AddrAU.f___asan_memset) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  set (mw := wbytes m (zw (W + off)) (repeat (ms_bb 0) (Z.to_nat n))).
  assert (AGW : agree_out [(W + off, n)] m mw).
  { subst mw. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite repeat_length; lia |].
    rewrite repeat_length, Z2Nat.id by lia. apply sub_franges_here; lia. }
  assert (Hso : same_outside m mw (W + off) (W + off + n)).
  { intros x Hx. subst mw. rewrite wbytes_const_lookup by lia.
    destruct ((W + off <=? bv_unsigned x) && (bv_unsigned x <? W + off + Z.of_nat (Z.to_nat n))) eqn:E; [|reflexivity].
    apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. apply Hx. lia. }
  assert (Hfw : filled mw (W + off) (W + off + n) (ms_bb 0)) by (subst mw; apply filled_wbytes_new'; lia).
  assert (Hagw : agree_out (stk_out (sp - 288) AM_STK) mw m').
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
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i),
        (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; lia. }
  assert (HKW : CSTL (set_window s w')) by (apply FillWin6aA.CSTL_set_window; [exact HK | exact Hl']).
  assert (HSW0 : stk_shz0 s6a_segs mw (sp - 288) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. pose proof HAM as (_ & AMW & _). unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  pose proof (WT mw m' (sp - 288) 4096 ltac:(unfold AM_STK in Hagw; exact Hagw) HSW0
                ltac:(unfold AM_STK in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  split.
  { apply (RIC mw m' (set_window s w') HRIW HKW Hag').
    apply (GW m mw m' Hag' HGR'). unfold mapped. intros x Hx. apply MF. lia. }
  split; [exact HKW | exact Hfr].
Qed.

Definition HWR0 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 104)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42)].
Definition HWR1 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  HWR0 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 172)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 180)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44)].
Definition HWR2 : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  HWR1 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 96)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34)].

Local Ltac run_hw s dirs rds :=
  let pins := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 64); (43%nat, 65537);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s] NoVals
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) F0'
      RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_hw HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let UWIN1 := fresh "UWIN1" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HL as ((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1);
  open_ri HRI;
  lazymatch goal with Hz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C5952 := fresh "C5952" in let C104 := fresh "C104" in let C172 := fresh "C172" in
    let C180 := fresh "C180" in let C96 := fresh "C96" in
    cellS Hz dsl_high_water C5952; cellS Hz dsl_window_size C104; cellS Hz dsl_strstart C172;
    cellS Hz dsl_lookahead C180; cellS Hz dsl_window C96;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C5952, C104, C172, C180, C96
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

Lemma hw_doneA_h : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0xa34)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aFa ()) [] "#8,qp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005TS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006mg008KS1C!sQ$O1g009kS1D!s5&f1O3g00;NS1E!s9$f2O2g00<iS1F!t>+f5!sL$>FS1Gg00>bS1Hf4!ss$@GS1If4O1!s]$Akg00C8S1Jg00DSS1K!vJ71!s/-!s%5!sA+!vq&LO1S1MO1S1NO1!s$/S1O!s71!s;%PQ!tD9!s{%OO1S1Q!s\5RQ!tz<!sT6Sg00E1S1T!w_B3HFWO<g00FNS1UQ1GQ1T!sO$O2Q1G!s0$g00FiS1V!tN'!ul&W!s6$!v92!sB&XO1S1YO1S1ZO1S1[O1S1\O2S1]O2S1^!wP$GFQ1JQ1PQ1RQ1SQ!txJQ!ts$g00HRS1_p,1SO2S1`!s:%I0S1ap,!us$IMS1bO2Q1]O!yG%J[!t>Zg00KgS1cQ1_g00LCS1dp,1pO1O2S1e!vQ$aQ!s:'g00MQS1fQ1WQ!{9+O2S1gO2S1h!t]$S1i!t`$Mn!ux]!t[%O;S1j!t[,k!t['!s:&Q!tD%l!u{,PG!tAcQTS1m!tA,n!tA'!s:&Q!uq&D!uq-oO2S1p!tS,R`!tScSoS1q!tS,r!tS'q!wK+U;S1s!xm/VI!tCcWVS1t!sI$!tD%uQ1c!tD$!s;'g00XaS1vg00Z9S1wg00ZWS1xg00\6S1y!v1'1S1zO2S1{O2S1|!tq,]T!yI,!v`,!s,$g00_1!u7WS1}O4!u<'!#3F-;O1S1~O1S20O1S21O1S22!zq023!s[$!t`,!#4,62!#3x&24O1S25O1S26O1S27O1S28O2S29!uS$`>!uS<Q!tr23!sH/O2S2:!s@$D!tW1!t0%;O1S2<O2S2=!t5$a[S2!t8D!x?&c7S2?Q!w^/2@!sk$dXS2A!t}I_g00f4S2B!sn1CO2Q1cQ2CQ1VQ!#6%%:O1S2DO2S2EO2S2F!t9$gVS2G!t~FaQ2@Q!s}%{!s_$i5!s\7fAf?O4g00jQS2HQ1wQ1CfAO1!xG-3g00jk!sc8Bf@O4Q!s^&vQ!{$$lGS2IfBO1O2Q1g!sd$mg!sd8CfA!sd,HfC!#4-$3g00oD!sW8DfB!t=310`S2JfD!t=%!u&/1!xE9fEfC!sk'g013]S2KfEO1g015=S2L!z~23O1O2!su$5Z!su8FfD!tb,DfF!zI03g0176!s^8GfE!uB48RS2MfG!uB%!sk0:0!sk8HfF!uB-;OfHO1Q2L!{a2!u:,=2!sm8IfG!z_01>RS2NfI!tW%cQ!s2%Q2D!#3~$1@!uI9JfH!sm1ASS2OfJ!sm%GQ!s2%g01C3S2P!s>%!sv$DU!sv8KfI!}3,1F3S2QfKO1!sY$GV!sY8LfJ!{f,PfLO1Q2QfL!zK'2g01I!uz9MfK!u31JNS2RfM!uz+!s2$Q2E!u&&L3!sm8NfL!sm1MOS2SfN!sm+!s2$!sm,Nn!sm8OfM!sm-Q1IfO!sh'!s2%!#3,,;O1S2TO2S2UO2O2Q!{^:PfN!vl'Q2?Q1yfPO1!s{$!#4i8fQfO!tR/2BQ1yfQ!#4]$V!uD&V!u@&Q!#4B8fRfP!wV,!tC$RO1O1!ss&R!tO&!{f$Q1x!s:-!v;$PJ!s{8SfQ!w&1QfQ1yfS!ti%W!ti&WQ!v-%g01SH!sn8TfR!sn1TfS2XfT!zn+!s2$Q1WO2O2fRQ!#Jn&UO2Q1U!}r/Q2IfV!y{'3!sC4J!sC'!tS'!sJ6M!sJ'D!sJ2g01VDS2Y!v>&V!v^$1z!si/2XfVO1Q2X!t,7C!sB$!tI/!#4['V!v,/O3O2!s$'g01WXS2ZQ1>!s%$Ug01X2S2[Q1Jp,3RNGg01Y@S2\p,2fxfZg01ZGS2]Q1<!#>5,!#Ll1!#M>-!sD57O1S2^O1S2_O1S2`O!#>g'aO1!s$7S2bg01ZjS2cO3S2dfYg01[FS2eO5Q!th'0Q!tc<!tN1!t4=fQ!t/%gfYQ2eO5!yJ%2HQ1=g01\`S2h!t5&5Q1W!sS&i!vc$]gS2jQ1a!#M,%1_1S2k!uy,!u[%S2lO1S2mO1S2nO2S2oO1S2pO3S2qQ16Q15O1S2r!xy%_OS2sg01_oS2tf0g01a<S2u!t<$bWS2vO3S2w!tl%Q2hf2f1O2S2xQ2hf\f1O2O3!#T;$i201rpB1120O2O2i211RpB0121O2f0!{C3X!{C?Y!{CFY!{C9Q!{>+YO!{>8Y!{>>Y!{>;Y!{>;!u36Z!u3FZ!u3CZ!u39Z!u3>Z!u3;Z!u39Q!}D-Q!}?-!{P+^Q2df]Q!{d3g!s:&!zt&qQ2rQ!y7,!y-$`!y-/!y%,!x|;Jf\!vRF]!vRC]!vR9]!vR>]!vR;]!vR:!te5^!teC^!te9^!te>^!te;^!te7!x7DbQ2dfa!x76a!x7Cd!x7QMf`!v+Ca!v+9a!v+>a!v+;a!v+8!t?2b!t?9b!t?>b!t?;b!t?5!wCDfQ2dfe!wC6e!wCCh!wCG!u^+d!u^9e!u^>e!u^;e!u^6!s{/f!s{>f!s{;f!s{3!vYDjQ2dfi!vY6i!vYCl!zvJ2Xfh!uB>i!uB;i!uB4!s]/j!s];j!s]1!uwDnQ2dfm!uw6m!uwCp!}oKCfl!t|;m!t|1g01c7!#[8Ep,3HD2p,3PV2p,3HAMO:Q1UQ1`Q!#G@%ap,1S!#Zk31!s+11Q14O1S2yO1S2zO1S2{!#@j$|!#B'0}O2S2~!#L+,1Q!sU$30O1S31O2S32O2S33Q!#Lk+!#dl+3!#H}'hQ!sN%5!s7$k!s='l!s=&6!s7$n!s='p!s=&7!s7$r!uP+!#a7'!uU4XO1S38!u+&39O1S3:O2S3;!sp&!#`w'|!s7&=!s{-a!#k@9!s%d2;O1!s$YS3>O1!teU1!s%@[!tFE!s$1S3?!s,%@O2!yh7!#Hj-8O1S3AO1S3B!sm5CO2!#n3%S3D!#n6&!wP&EO2S3F!#9U$S3G!s,%H!s,%I!s,%J!|l$,3HUBg01dWS3K!|3%!|-&O3Q!s82!~[DtQ2dfs!~[6s!~[Cv!~[Ig01emS3L!}D+!v?$MO2S3NQ1_O3Q1cQ!#oH&!s2%!{E+O2!#3-%3L!{Y,!sb%O!sb%!sE,!#k^'WO2S3P!sE3j!sE0Q!tH&ug01fM!vP,4HUBTO3Q1ef{Q!#vu,p+01BO3!#P`$giS3R!sA0C!t9&=Q2h!s6$!#Mm&!#fc%2cO3S3SO2Q!#Mm%!#4G/!yT+4O1S3TO1S3UO1S3V!yL'!u%$!~8$Y!#7uDp+01EQ2dp+01D!xF5!s=,!xI=p+01G!xLD!uz2E!#:t+!u}'FQ2iO2Q2p!sA8!v@$3M!v;&Z!v;&!#vi$!#v]$3[O1S3\!sd=1KQ2^O1S3]!sl&^!w%=2Q2yO1S3_!}D,`O2S3aO1S3b!t2@11!t5&cO1S3d!t:&e!x=C!tC%{O1S3f!~g3gO2O1S3h!uRAzO1S3i!t>&j!t>%3@O1S3k!u#A2Q1MO1S3lO1S3m!sg&n!u#:2Q1Y!td%oO1S3pO1S3q!tn%r!t5ANO1S3s!t,&t!t,4~O1S3u!sp%v!u#D1Q1LO1S3wO1S3xO1S3y!t$&z!t$03:!sx%{!}'2!ww13w!uI%|!sj&}!us9!x}%S3~O1S40!t#$4!#T%/O2!#43%!t5'GQ!~#$!}AKI!}A&H!}A9H!}AFK!}AA!s>%!#6m%!tt'H!}1=IQ!|{$!|f7IQ!|P$!{u7IQ!{W$!zp7IQ!zZ$!zR7IQ!z4$!y^7IQ!yH$!y/7IQ!xa$!xP4IQ!x5$!wg6!sg2J!uY=J!uY=J!uY=J!uY=J!uY=J!uY=J!uY:J!uY9!sJ0K!z@QM!z@&L!z@9L!z@FO!z@VL!wJ=M!wJ=M!wJ=M!wJ=M!wJ=M!wJ=M!wJ:M!wJ:!se2N!u<=N!u<=N!u<=N!u<=N!u<=N!u<:N!u<7!sH0O!y^QQ!y^&P!y^9P!y^FS!y^VP!w,=Q!w,=Q!w,=Q!w,=Q!w,=Q!w,:Q!w,8!sc2R!tw=R!tw=R!tw=R!tw=R!tw:R!tw5!sF0S!x|QU!x|&T!x|9T!x|FW!x|VT!vh=U!vh=U!vh=U!vh=U!vh:U!vh6!sa2V!tZ=V!tZ=V!tZ=V!tZ:V!tZ3!sD0W!xBQY!xB&X!xB9X!xBF[!xBVX!vK=Y!vK=Y!vK=Y!vK:Y!vK4!s_2Z!t==Z!t==Z!t=:Z!t=1!sB0[!w`Q]!w`&\!w`9\!w`F_!w`V\!v-=]!v-=]!v-:]!v-2!s]2^!sx=^!sx:^!sx/!s@0_!v~Qa!v~&`!v~9`!v~Fc!v~V`!ui=a!ui:a!ui0!s[2b!s[:b!s[,!s>0c!vDQe!vD&d!vD9d!vDFg!vDVd!uL:e!uL:f!uL,!se%!$S|T!sm$!t2$O;!#[;$iFS42!$E/-!uD$!#_R/!s[$O9!sV%jQS43!t;&!t,/+01g!vA$g01klS44!tc-2ds!sF0mFS45!s8$Q2L!#aa$1TO2S46Q1T!yI%!sF&!#R3$b!s:0!#hO'!$%6'!s?+j!s?;!#_''o!s?2!#h>'s!s?$g01nPS47g01o]!vu3dsO4S48!w:&!uG$!ss$1=g0216S49!wu$A!sG%f0O1g021OS4:Q1@O1S4;O3O1S4<Q!sP++01if1O1Q!sB%!y=%i221x!yZ$2!w|,g!$6D$!s$3!{EGj!{E&i!{E9i!{EF!#rpD!y[5i!y[4h!y[$Q!yV;j!tR%!yQ7!sA'!w}$jQ!y?4j!y?6j!y?;j!y?;j!y?;j!y?4Q47Q!xy/j!xy'Q!xM2l!xM4!xH3j!xH:!vH>k!vH=k!vH/k!vH5k!vH6k!vH;k!vH;k!vH;k!vHDk!vH;m!vHDk!vH7!{hGn!{h&m!{h9m!{hE20!{hE!ws:m!ws=n!ws/n!ws5n!ws6n!ws;n!ws;n!ws;n!wsDn!ws:!v,$!wsAn!ws8!v#:o!v#/o!v#5o!v#6o!v#;o!v#;o!v#;o!v#Do!v#;1!v#Do!v#5!zrF22!zr%21!zr8!s=&!zrA4!zrE!wR521!wR-22!wR422!wR522!wR:22!wR:22!wR:22!wRC22!wR;4!wRC22!wR6!tH+3!ub53!ub63!ub;3!ub;3!ub;3!ubD3!ub;5!ubD3!ub3!z4G6!z4&5!z495!z4F8!z4E!us$5!w556!w566!w5;6!w5;6!w5;6!w5D6!w5;8!w5D6!w54!tF+7!uM67!uM;7!uM;7!uM;7!uMD7!uM;9!uMD7!uM1!yZG:!yZ&9!yZ99!yZF<!yZJ9!vx6:!vx;:!vx;:!vx;:!vxD:!vx;<!vxD:!vx2!tD+;!u7;;!u7;;!u7;;!u7D;!u7;=!u7D;!u7/!y/G>!y/&=!y/9=!y/F@!y/J=!vb;>!vb;>!vb;>!vbD>!vb;@!vbD>!vb0!tB+?!tt;?!tt;?!ttD?!tt;A!ttD?!tt,!xVGB!xV&A!xV9A!xVFD!xVJA!vG;B!vG;B!vGDB!vG;D!vGDB!vG-!t@+C!tY;C!tYDC!tY;E!tYDC!tY'!wxGF!wx&E!wx9E!wxFH!wxJE!v+;F!v+DF!v+;H!v+DF!v++!t>+G!t>DG!t>;I!t>DG!t>%!wBGJ!wB&I!wB9I!wBFL!wBJI!uiDJ!ui;L!uiD!$r^%Q1Ug0221S4=!$;J&2Kg023MS4>p,1SO1O3Q!sC24l!#KN%dsO2S4?!#f6G2N!vX&M!vX9M!vXFP!vXBI!tx/MQ!u89NQ!u$$!uo$6KS4@Q1Jp+02OQ2og027SS4AQ!s%7g0282S4BO1O1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IQ1ag028QS4J!$:J63TO1S4K!sq%LO1S4MO2S4N!sK$XO1S4OO2Q3[O2S4PO5!xj$!tw,!$iJ%Q!$iE-11Q3AO1S4!$s'$4!$r%%S4SQ!t\$Q4JQ3aQ!s~-T!s~H!$Iw$S4U!sv'V!sv-X!sv/W!tvK19!$?#%4X!s{'Y!s{%!vF'!u4$2S4Z!sy?20!sK%[!sb12l!s=%\!t]IZ!$@_'2S4]!sq1!u'02Q2|O1S4^!sW+1S4_O2S4`!t8B3p!t-'a!u]2X!s=%b!xPL8!tK,O2S4c!t~4!$>B$d!sE%e!tgC9!so'f!uo:3c!u`'g!sO%hO5g028oS4iO2!s$1!~cGR!~c&Q!~c9Q!~cFT!~cB1!uf,QQ2oQ4IQ!|Q4RQ!{}%!{j4RQ!{F%!{34RQ!zb%!zQ4RQ!z?%!z-4RQ!ye%!y54RQ!xv%!xe4RQ!x?%!w~4RQ!wg%4hO5Q!w?6!sR/S!uQ;S!uQ;S!uQ;S!uQ;S!uQ;S!uQ;S!uQ;S!uQ?!yhGV!yh&U!yh9U!yhFX!#=#D!t}'U!v|;V!v|;V!v|;V!v|;V!v|;V!v|;V!v|;V!v|@!sP/W!u6;W!u6;W!u6;W!u6;W!u6;W!u6;W!u6=!y2GZ!y2&Y!y29Y!y2F\!y2MY!va;Z!va;Z!va;Z!va;Z!va;Z!va;Z!va>!sN/[!ts;[!ts;[!ts;[!ts;[!ts;[!ts;!xTG^!xT&]!xT9]!xTF`!xTM]!vF;^!vF;^!vF;^!vF;^!vF;^!vF<!sL/_!tX;_!tX;_!tX;_!tX;_!tX9!wvGb!wv&a!wv9a!wvFd!wvMa!v';b!v';b!v';b!v';b!v':!sJ/c!t=;c!t=;c!t=;c!t=7!w@Gf!w@&e!w@9e!w@Fh!w@Me!uh;f!uh;f!uh;f!uh8!sH/g!sz;g!sz;g!sz5!vbG!$0n%2!$0n82!$0nE2l!vbMi!uM;j!uM;j!uM6!sF/k!s_;k!s_3!v+G!$'2%2!$'282!$'2E30!v+Mm!u2;n!u24!sD/o!sD1!uNF3!#}f%3!#}f83!#}fE34!uNL31!to2!u3-33!#TD8x!#NT$j!#O#&kQ!#TD$!%$+'!sU'!$l7$:!#PD-l!v\1!t1:!%iU+S4mO2S4nQ!#W}&9KS4o!#Q~-jO1S4pO2S4q!%#D%!#Ui$rO2S4sQ3@O2S4t!tEH3l!tA%u!s,%vO2S4w!v;$q!sfB!$n^$S4xO2S4yQ4IQ3X!sY?!#S+&z!uN$!%'\'!tsHUO1S4{!vq,|!wE&4oQ4NQ!un%}!un&~!syB4L!sl&50!u^$N!u'@!#T6$51!t?+!wK$!t@$52!t@%53!sh?!#Xn%54!u%,!x8-u!sC%5!sx&6!sx&7!tb@U!s[%8Q4IQ55!ue@~!sQ%9Q4Ip,1S!sR?3!%,M$5:!tw,3a!tf&;!tf&<!sg@9!sg%=!sg-X!sg&>!sg&?!#M/5!s$,!#31F!$&c%3!$&c83!$&cE3!$&cBT!uW,5Q!~I%!}{46Q!}W%!|u46Q!|N:6Q!|4:6Q!{zA6Q!{V%!{@46Q!{%:6Q!zo%!zX46Q!zF%!yw46Q!ye:6Q!yS;6Q!yA%!y'46Q!xq%!x[C!sZ/7!vm;7!vm;7!vm;7!vmB7!vm;7!vm;7!vm;7!vm;7!vm;7!vm<7!vm;7!vmG!|HG!$,Q%3!$,Q83!$,QE3<!#<SL9!x@;:!x@;:!x@;:!x@B:!x@;:!x@;:!x@;:!x@;:!x@;:!x@<:!x@;:!x@H!sX/;!vR;;!vR;;!vRB;!vR;;!vR;;!vR;;!vR;;!vR;;!vR<;!vR;;!vRE!{jG!$04%3!$0483!$04E3@!{jM=!w};>!w};>!w}B>!w};>!w};>!w};>!w};>!w};>!w}<>!w};>!w}F!sV/?!v7;?!v7B?!v7;?!v7;?!v7;?!v7;?!v7;?!v7<?!v7;?!v7C!{4G!$2j%3!$2j83!$2jE3D!{4MA!wb;B!wbBB!wb;B!wb;B!wb;B!wb;B!wb;B!wb<B!wb;B!wbD!sT/C!utBC!ut;C!ut;C!ut;C!ut;C!ut;C!ut<C!ut;C!utA!zVG!$5H%3!$5H83!$5HE3H!zVME!wGBF!wG;F!wG;F!wG;F!wG;F!wG;F!wG<F!wG;F!wGB!sR/G!uR;G!uR;G!uR;G!uR;G!uR;G!uR<G!uR;G!uR?!yqG!$7w%3!$7w83!$7wE3L!yqMI!v};J!v};J!v};J!v};J!v};J!v}<J!v};J!v}@!sP/K!u7;K!u7;K!u7;K!u7;K!u7<K!u7;K!u7=!y4G!$:S%3!$:S83!$:SE3P!y4MM!vb;N!vb;N!vb;N!vb;N!vb<N!vb;N!vb>!sN/O!tt;O!tt;O!tt;O!tt<O!tt;O!tt;!xVG!$4F%3!$4F83!$4FE3T!xVMQ!vG;R!vG;R!vG;R!vG<R!vG;R!vG<!sL/S!tY;S!tY;S!tY<S!tY;S!tY9!wxG!$2V%3!$2V83!$2VE3!$2VL3U!v+;V!v+;V!v+<V!v+;V!v+:!sJ/W!t>;W!t><W!t>;W!t>7!wBG!$0f%3!$0f83!$0fE3!$0fL3Y!ui;Z!ui<Z!ui;Z!ui8!sH/[!s{<[!s{;[!s{5!vdG!$-v%3!$-v83!$-vE3!$-vL3]!uN<^!uN;^!uN6!sF/_!s_;_!s_3!v,G!$,,%3!$,,83!$,,E3!$,,L3a!u2;b!u24!sD/c!sD1!uNG!$';%3!$';83!$';E3!$';L3e!to1g029h!$V/%!%9-L!%z:%4HSHW!%z5$p,6HLFim!u%$!s'$f!t<$O@g02;Ep!%2[/!s}&sp!sS$O6!$Sr$<_S5@!uD$O1!s8%>=S5A!s80?`S5B!u@&hp!$mD%!v9$!s=,!$gR/!sB4j!sB>!$]`,!sB4!$Y`,!sB$1w!s%$G!&[6+f1O2S5C!%y]$!&=1$Q1|O2S5D!%rO$f2O2S5Eg02A4S5F!t&&mf4f3O4!x&+!s++i234len'!x>$3i242P!s2%4!v&%BGS5G!v&,2!%;~$!sC&C^S5H!v,5!%t5%Q1{O2S5IQ!sJ%i!u;,Q1{!y^'O2!s$3!{4Gk!{4&j!{49j!{4Fm!{4D!y>%j!y+$Q!y9%k!s3&!wy'k!y49k!y4>k!y4>k!y4>k!y4;5CQ5DQ5EQ!x['40!x[;!xS%!xM+Q!xH+k!xH0!ww&!%7I2!x8+l!x8K!vV+l!vV2l!vV9l!vV>l!vV>l!vV>l!vVM1!vVTl!vV7l!vV;m!vVH!{fGo!{f&n!{f9n!{fE41!{fE!x%$n!x%2o!x%9o!x%>o!x%>o!x%>o!x%M4!x%To!x%7o!x%:40!x%I!u4-40!vG840!vG=40!vG=40!vG=40!vGM5!vGS40!vG6!u<2!vG-1!vGF!{HF43!{H%42!{H8!s=&!{HA5!{HE!v_'2!wr93!wr>3!wr>3!wr>3!wrM8!wrT3!wr73!wr;4!wrG!u2/4!v->4!v->4!v->4!v-M9!v-T4!v-74!v-;5!v-D!zxG7!zx&6!zx96!zxF9!zxM6!wY>7!wY>7!wY>7!wYM<!wYT7!wY77!wY;8!wYE!u0/8!uh>8!uh>8!uhM=!uhT8!uh78!uh;9!uhB!zAG;!zA&:!zA9:!zAF=!zAM:!w;>;!w;>;!w;M@!w;T;!w;7;!w;;<!w;C!u-/<!uJ><!uJMA!uJT<!uJ7<!uJ;=!uJ@!y]G?!y]&>!y]9>!y]FA!y]M>!vu>?!vuMD!vuT?!vu7?!vu;@!vuA!u+/@!u+ME!u+T@!u+7@!u+;A!u+>!xyGC!xy&B!xy9B!xyFE!xyMB!vWMH!vWTC!vW7C!vW;D!vW>!#]'$g02E9!#\i9O5!#Xw$FTS5J!#E:&2S5K!tH$J!tC02S5L!s='j!s=0M!s='!|--2S5N!s='!vJ-2S5O!s='!u-/!zW$1G!$Y/$GlQ1T!&R\'Q3EO2O2S5PO2S5QO2S5RO2S5SO2S5T!y3GH!y3&G!y39G!y3FJ!y3EKQ5T!uQ$LQ5S!teGL!te&K!te9K!teFN!teE!t\$1UQ5MQ5R!teGP!te&O!te9O!teFR!teE!t\$1UQ5NQ5Q!teGT!te&S!te9S!teFV!teE!t\$1UQ5OQ5P!teGX!te&W!te9W!teFZ!teEOQ5Pg02IF!%sW14Y!~7++04Xg02JZS5Ug02K5S5V!sTAO8!~[%LFS5W!#4'%Y!sD,4!sD%MWS5X!sD<NfS5Y!sD<P5S5Z!sD'!~f+!#42%1SQ1y!sU%1O6g02QFS5[!sr,2zp!sG-4!#:`&p+02`O3O9!#l<'4Y!%6R612Q!%9;/5\O2S5!%9q$I!s|'5g02RU!vE3Z!vE/YQ5UQ!vi5!sJ1!vi$Q!vd+Z!s?,!#7j$X!s?;Y!s?;!vU'Z!vU<YO1O6Q!vP+Z!vP/Y!vP3a!vP1ZQ4q!v$$H!sT'5g02Sj!u\3[!u\/Z!v$9!sJ1!v$2[!s?,!v$1!s?4Y!s?;!v$'[!v$<Z!v$1[!v$/Z!v$3b!v$1[Q3XQ4EQ2P!sT'5g02U<!u\3\!u\/[!v$9!sJ1!v$2\!s?,!v$1!s?4Y!s?;!v$'\!v$<[!v$1\!v$/[!v$3c!v$1\Q3a!v$$Q!sT'5g02VO!u\3]!u\/\!v$9!sJ1!v$2]!s?,!v$1!s?4Y!s?;!v$']!v$<\!v$1]!v$/\!v$3d!v$1]Q55!|+$!#A4%!v#$W_S5^g02Y0!&oc%2mO1S5_Q1aQ4M!s7$4O1S5`O2O2S5ap!#y?8O6S5bQ4BQ4AQ4BO1g02ZBS5c!#Do%1_Q1_O4S5dg02Zb!'QT/5a!#zAA!'QT%5eg02\2S5fg02\]S5g!t>-O!&jV'!'Ft&S5hg02]5S5ig02]ZS5jQ1wQ5gg02^9S5kQ1cg02^YS5lQ4BQ1_g02_;S5m!u#%O2S5n!t,'!s}'Q!sD&!t3,oO<g02_US5p!$mv+q!&uV%3XO2!s1&!s?%!'V|$_Q5>O2!#G\-S5sg02`FS5t!#E\,WO2S5uQ!'ZJ%_!s7&v!t''QO2S5w!sm1xQ5t!#Ep+3MO2S5yQ!'XD%_!s7&z!s4'OO2S5{!sh1|g02a7S5}!$wo'5~!vz'WO2S60!sd'[!w;+!uS$6!%V'%S6!uQ&S63Q5v!$#n$a_S64!sx%f1O3pB0000i252HapB0125S65!sS%Q5r!#>q,5S66Q5t!{h$!u3$67Q1`Q!u9,NO2S68!u9069Q!u4%1\O2S6:Q!u%+1\!y>,]!wH'S6;!s/'<!tQ&!ty%1\!ty,!ts'=!sH&!sv&]O2S6>!t~1?Q5!}h%!v4%@!t~$!xg+2!xg26A!t{&31O2S6B!t{,3!{;,3!s\+S6C!s/'D!t{031!t{5E!t{032O2S6F!t{1G!tL&2DO2S6H!tL,2D!tL+2E!tL,I!s/'J!tL02D!tL5K!tL02EO2S6L!tL1MQ5p!${y'6N!|9'NO2!vP,4}!vP3OQ5pQ!$zC&6P!vx'5!s\/56!s\3Q!t:$q!s\&R!t+'qO2S6S!t=-s!s_3T!vA'TO2S6U!vA-T!vA,U!vA,V!s/'W!vA1T!vA5X!vA1UO2S6Y!vA1Z!~/$m!~q/6[Q1nQ!~f,PO2S6\!u'1]Q5p!${w'6^!sQ'a!vB0;!ua3_f{!}8$vf4f0f1O2i261!}W%6S6`Q5vQ!tn$!s5$af5Q5mg02bCS6bg02biS6!#3-'O2Q60eS6dO1S6eQ6Vf~!t%&<!t%%!s|'f!s|$L!s|'gf=Q!s[%hQ6Ip+01B!s^&A!s^1i!s^$F!s^'jfB!s^&kQ6Cp+01E!s^&G!s^1l!s^$>!s^'mfH!s^&nQ6;p+01H!s^&M!s^1oQ5v!#4J$!s5$pfN!s^&qQ62g02cJS6rg02cjS6sO1g02dVS6tQ!s3&e6S6uQ1w!s3%TS6v!s3'f2S6wg02fVS6x!s;'gAS6yg02g`S6zQ6zg02h@S6{g02h`S6|Q1wg02iKS6}!#:M'6~g02inS70Q!s<&!#:E'71O4g02jUS72O7g02k5Q!t;&Q6{O2S73g02kWf0f2Q5mQ2sg02lIS74O2S75Q2H!s9&if0f2O2Q74O3dg02m!#[i$_f1O3O4S76i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9Q5hf0i2:7__arith!s<$:i2;9__sat5969!s9$;i2<!s9+8!s9$<i2=2z!sX%=i2>!sE+6!s9$>i2?!s9+5!s9$?!sR'@!s?+3!s9$@i2A!s9+2!s9$A!sR'B!s?+1!s9$Bi2C!s9+0!s9$C!sR'D!s?'5!tR%Di2E!s9+!tR%E!sR'F!s?+!tR%Fi2G!s9+4!s9$G!sX-Di2H!sE+7!s9$Hi2I!s9+!v2%Ii2J!s9+!vX%J!tq-B!s+$!uQ%@i2K!u>+!t>%K!s+$!vD%>i2L!sE+!t>%L!s+$<!s+$;i2M!sE'7!u|%Mi2N!s9+!vJ%Ni2O!s9+!vv%OO4Q5fQ5g!#B9'4H!#6E%!#BA%4OO2S77Q5iQ!#C9&Q5kQ1cQ5l!#Bn4oQ4HQ4O!#Bw%!sb%8O<Q5qQ5sQ5uQ5xQ5yQ5|Q5~Q63Q65Q66Q67Q69Q6:Q6<Q6=Q6?Q6@Q6AQ6BQ6DQ6EQ6GQ6HQ6JQ6KQ6MQ6NQ6OQ6PQ6QQ6RQ6TQ6UQ6WQ6XQ6ZQ6[Q6]Q6^Q!#6?&6`Q6aQ!#5M,6fQ6gQ!#5%06iQ6jQ!#4]06lQ6mQ!#4906oQ6pQ6qQ62Q6rQ6sO1Q!#3^%Q!#3Y%Q!#3T%Q6w!~5,yQ6z!s%${Q6|Q1wQ71Q!~y+!vG%9O4Q72O7Q73Q7!zq%!xY%!yd%9Q77f!xK%:!xd%!xp-=!y=%!yI-!s8%@!s+$A!s8-!z4%C!s8-D!s+$E!s8-F!s+$!{W0!s+$H!s+$I!s+$!{0<!s+$!z{0!s+$!zn0!s+$M!s+$N!s+$!zG$g!#Kv,n4S7:g02nTS7;!#K~$O2S7<Q5bO2S7=O2eO7g02o4S7>g030AS7?Q7<Q4BQ5bQ5dO4S7@Q!s:&!zf&!s?+AO2Q5^Q!#M;%CQ5dQ5e!{p'BQ4CO2Q60!{[:BQ1_Q5nQ4CQ1W!#KJ&WO2S7B!{Q~!{QC|!{Q2p+01@!{T6C!{T6F!{T6I!{Tp6~!{T,!vJ%C!{TC60!{T~!{T~!{TK!z'%CQ4HO2S7!$K?$W!~i&E!z9:!z0$7B!#6d%78O<S7F!z1~!z1~!z1~!z1%7CQ70Q!#6TEE!y~7S7!y#%!#6W~!#6W~!#6W2CQ7=O2S7HeO7Q7>Q!#5r+C!#5m+I!#5m+!#>M&!#5r1!s=+!#>d0!~1%J!#>dL!{/&!#6-~!#6-A}!z{6A!z{6D!z{6G!z{6J!#>\u!#5{D7J!#5{~!#5{~!#5{J7DQ7EQ!#5<~!#5<A!y?x!#3d~!#3d~!#3d5!#3Y+AQ7IO2g030]S7Kg0328S7LQ1GQ2~!#i^+!#eZ$hp,1SO2O2S7Mf0!s\$2RS7NQ7MO1Q7KQ!s_%1a!&sp'5aO2S7O!s-&P!sw4Q7O!sv%Q!#Rr$NQ7Q!sq/7P!tA%!t^&!sT'Rf4!sT&R!sT,!']3$GQ3!%WC$!$+h+!'ZVp!s%425!#yC+!s$YS7S!#h@'O2Q3<!u\%Tf<!u\&T!u\0!+CL$p!u\17S!#]z'O2Q37!si%UfA!si&U!si0!#j-$l!si5j!si,6!si%VfF!si&V!si/3!+,p$h!si5!xQ,35!si%WfK!si&W!tT0`!xE&!si2!xa&33!sd%XfP!sd&XO1g033o!$&K$!#oZEp,2HF!&|;%35PS7Y!$'-&<Q2L!y0L!xX%!y0-!%dS$!s$ES7ZQ2<O2O3S7[Q1UQ!tO'g036XS7\Q2<O1S7]Q2LQ7\Q7ZO1Q7]!sW%^!sW/!|`+3CO2S7_Q3CO3S7`!sJ/p,1SQ2}O3S7a!sb0!$80/S7b!sC1!&O9-S7c!sC1!$6w,3S7d!sC1!#p3':O3S7eQ1UQ5I!sF-!$965S7f!wT%81S7g!u-4h!t/$g!u-9i!sC1!u-1j!sC1!u-1k!sC1!u-1l!u-'g!u-@m!ur053!#5=$Q4oQ2LQ2~!#aa-n!#g[$7oQ5!{>$!s@,pO3S7q!vd1!%g%$!ua'!s`%r!{z$!t101h!so,!sL$Q7r!t'/O3S7s!t$7j!t$0t!t$6l!t$4t!t$3u!t$7m!t$0v!t$6p!t$4v!t$3w!s}4q!s}0x!s}53;!s}4x!s}3yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<!#4Y$7[Q8<!$7oFm!$7o%l!$7o8l!$7oEo!$7oC!t\%1UQ7^Q8;!teF51!te%50!te8!s=&!te@53!teE!t\$1UQ7`Q8:!teG5!te&4!te94!teF7!teE!t\$1UQ7aQ89!teG9!te&8!te98!teF;!teE!t\$1UQ7bQ88!teG=!te&<!te9<!teF?!teE!t\$1UQ7cQ87!teGA!te&@!te9@!teFC!teE!t\$1UQ7dQ86!teG!'nP%5!'nP85!'nPE5!'nPD!t\%1UQ7eQ85!teG!'et%5!'et85!'etE5K!teE!t\$1UQ7fQ84!teG!'`A%5!'`A85!'`AE5O!teE!t\$1UQ7hQ8!&\vF5!'[H%5!'[H85!'[HE5S!teE!t\$1UQ7iQ8!$U~F5!'W1%5!'W185!'W1E5W!teE!t\$1UQ7jQ81!teG!'ST%5!'ST85!'STE5[!teE!t\$1UQ7kQ80!teG!'PY%5!'PY85!'PYE5_!teE!t\$1UQ7lQ7~!teG!'N@%5!'N@85!'N@E5c!teE!t\$1UQ7mQ7}!teG!'La%5!'La85!'LaE5g!teE!t\$1UQ7qQ7|!teGi!te&h!te9h!teFk!teE!t\$1UQ7sQ7{!teG!#BN%5!#BN85!#BNE5!#BNE!t\$1UQ7uQ7z!teF6!#BN%6!#BN86!#BNE6!#BNE!t\$1UQ7wQ7y!teG!#BN%6!#BN86!#BNE6!#BNEwQ7yg039SS8=g03:4S8>g03;BS8?Q1Jp+066g03<NS8@!sy$g03=XS8AQ1wg03>5S8BQ1wp,1SQ!s0&2sp!s1%!#MR+!s5&j!s51m!s51q!s51!#OR'!s6&!&<n'!s6&D!s62H!vS$!s6,I!s612P!s62Q!s6'6rQ1wO1O3!s$;g03>US8C!s0$?bS8DQ2!t++2M!s0+J!s0'1x!$K=$6!#\o$4g03@mS8EO4S8FO3S8Gg03B7S8Hg03CES8Ig03DSS8Jg03EaS8K!&p67!s%XIO1S8LO1S8MO1S8NO1S8OO1S8PO1S8QO1S8RO1S8SO1S8TO1S8UO1S8VO1S8WO1S8XO1S8YO1S8ZO1S8[O1S8\O1S8]O1S8^O1S8_O1S8`O1S8aO1S8bO1S8cO1S8dg03FoS8eQ5\O1O2S8f!$G^$8gQ3@!tn$BO1Q8eQ1_O1O4S8hQ8BQ!zA$H=S8iQ2vg03IK!sI'!sQ/j!sQ%Q8HQ!vO%!tB%kO1S8lQ4mQ4IQ8JQ8!s+%dQ8eQ4!&;@$8m!tT&nQ8e!+/Y$8oO2S8pO4S8q!s~-n!tu:r!sJ'!tS/lQ4v!tC$mO4S8s!s@-dQ4p!s@$!xG=!u-%tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O4S8}!t005\!t0,!sK%~O1S90O4S91!sP'iQ74g03J=Q90Q!sl$92Q6rQ8>O1O3S93O3S94O3S95O3S96O3S97O3S98O3S99O3S9:g03JoS9;!~}'!#[l%Q5]p+024!#mq~!#mq>p+02T!#mt42W!#mt42Z!#mt42]!#mt42`!#t51p-0Q1w!#t;2g03LKS9<Q1wf1O2S9=!#tE&g03LiS9>!#tJ6g03MMS9?!#tf8!$+,@g03N1S9@g03NXS9AQ1wQ13O2S9B!#u:%S9Cg03O;S9D!sp7f3O6S9EO7S9FQ4:Q6zO1Q9CO8!#ur:i2P4__x1pB012Pi2Q4__p!s4%QS9G!v7&!#lF%_f0O2S9H!v+%I!s:&!s3$J!#:',P!s+$QS9Kf0!#h?%1]O2S9Lp,1Sp+06RO!$>?$!#w6~!#w6~!#w6=S9M!|8~!|8~!|8I!$4Ol2}O2S9N!#}RB!$P{%}O2!#}Z~!#}Z~!#}ZDS9O!yJ7!$Zo$KQ3oO1S9P!$;t$!$Q~$!s4$!$Zt%VQ1W!s7$S9QO!$TA&9R!s/%!$T>/9P!$T>2!$T;/9QO2S9S!~$-5!zw~!zw2V!zw6Y!zw6\!zw6_!zw6b!#812!&e7$iQ5vfR!$RE/9TQ5vQ!un$126fS!$RB$9UQ9Rp-0!#8i8Q!#8Z+Q!#8U8Q!#8P99EQ!#8jUg03O_S9VQ1wQ9BQ9NO3S9WQ9@g03PBS9XQ!$72$10Q30!#>1$Y!|h'!#8x94O6S9ZO7O7!#8w'!}r@!t=$Q!t80oO1O3!t5&!#9Y<!#9Q$!#9I$i2R4__p!wA%!v}-1Uf1!#9\&af0!~{&[Q32O2f!%4]%!sA$1!sA$Q!{P,!#9h-!s+$Rf0Q3JQ1`!#9c%5_O!$OQ$:!}%-!}5%=!}G-!#3Q~!#3Q~!#3Q1i2S!$Q4'!#<R$Si2T!s9+!v$%TS9\!#:C~!#:C~!#:CG!}gB!#BzU9B!{d$!}7'!#:a$5\O2S9]O3S9^!#B~'_!soB^Q70Q9W!|E'7!|EA!#B\'f0!|$%!tB%`O2S9aQ1cQ9`Q9[!#UT$112Pf0p,1SO!$W2$!$:M~!$:M~!$:M>:Q2ZQ6t!'~r$9bQ9bQ1!+/5$?Q9bO1S9cg03PeS9d!#L7%7!+Tp$g03QkS9eQ!#X?$8Q8AQ1wQ!#X5~!#X5S6!#X516!#X516!#X516O!#X5EQ8CO3Q!#X''6!#X''6!#X''6!#X'-6!#X'$Q8EO4S9fQ8gO!&jF$O1!#S9&O4g03S5S9gQ9b!#J3$h!+0]%wg03SWS9if0O1Q9eQ9f!#Sg'2O3S9jO2i2U2bs!{G$UO2eQ!#]%+Q8FQ8hO4eQ8=Q8>Q8GQ8jQ99Q5n!t+%Q9e!sJ$!sx'S9kQ9kO3!sk4jO4eS9l!sn-qQ98g03TTS9m!sQ+!&]y&Q4tp+02mg03UhS9nQ1wQ4t!w0$!tE$4tf0O3i2V1z!u-$V!$_d&tO2Q3L!sR$!+rD$fQ3MQ5k!#Z@$9oO2S9pO2S9qO2g03VFS9rQ4tQ9qg03ViS9s!$qX'9t!'Pb&wQ4rQ1_O3S9uO1S9v!s<'qQ1aQ1fQ4rQ4s!tH&!sd'w!#aJ+S9xg03WJS9y!sF,zQ6!#<R'_Q9w!#Dp$9w!sE$!#Dg+{g03X1S9|!s`,}Q1c!t`&2S9~!sk$!s7$!sk%GQ9!$kU$!sk+:0g03XXS:1!sk+:2Q9u!u='s!uS$!sS'3g03Y>S:4!sS,5!sS,9wQ4q!sS,6!sd$!s=$1wQ9s!%#h&Q!vC+3X!vC,5>!vC%!%$5&:7!vC,Q9y!sc+!v8/:7!v8%:7!v80Q9|!t:,!uz-!sU%GQ:7!uz0Q:1!sU,!uB'5>!uo-Q:4!sH5:7Q3X!sH+5>!s:&!ua&a!ua3a!ua-;!ua&!$uX%:8!ua2a!ua68!ua&8!ua5a!ua68!ua&8!ua5a!ua3;!ua3!sH3:8Q3a!ua,;!s:&!ua%!${2%!ua,55!ua-6!ua%!${W&:9!ua1!sc'!ua09!ua&9!ua4!t:+!ua/9!ua&9!ua4!sU+!ua+6!ua2!sH4:9Q55!ua,6!s:&!ua$!%%n+::!ue+!s;$!uf,2!uf$!sP-;!~J-:<Q9y!sB-=!un1;!un&;!un0S:>Q9|!s\-?!uu1;!uu&;!~72@Q:1!s\-A!u|-2!~30BQ:4!sO-C!v'-;p,1S!sP,D!sa$w!t:$!xj$!%%T%!xj,4N!#5M,}!#5M%!%%y%:E!xj1!sc'!uz0E!uz&E!xj4!t:+!us/E!us&E!xj4!sU+!#4y'}!xj2!sH4:EQ4N!sH+4}!s:&!ua%!%4g0:F!#8O+1W!#8O$:GO1S:H!s<'!sV+a!,g1%!$>o-!sk%IO2Q3Q!y7/JQ9y!sL3KQ60Q1UQ5wQ1cQ3Q!%$P%!sY'LQ9|!sY3MQ!$dl$1_O2S:N!vO&1W!t<$Q1G!sl$!yD0OQ:1!sl3PQ:G!v9'I!yI0QQ:4!sT3R!sT,3Q!$L\+!sZ+S!sk$!sC%!vp%!%+f/:TQ!vZ,m!vZ7!sU1UO2Q3P!vZ/V!vZ$!sL1W!vZ&6\!vZ$P!vZ2X!vZ$!sY1YQ!vO0P!vO&P!vO2Z!vO$!sa1[!vO-U!vO0\!vO$!sT1]!vO-P!$Pp+!sZ+^!sk$!sC%!vO%!%;@/:_!zA,3M!zA&`O1S:a!ve'q!ve03M!$D1/!sk%bO2Q3O!ve/c!ve$!sL1dQ!%7Q%!s4$!$KT${!vp$O!s:$!v5,f!vp$!sd1g!sP$M!zL&h!v{&3M!tG$!v{$O!v{2i!v{$!sl1jQ:`!v{'b!v{0k!v{$!sT1l!sT,3O!$UX+!sZ+m!sk$!sC%!#8&'!sa%nQ!v`'!#8&,!v[$!sK-oO2Q3N!vV/p!#8&&!sG%qQ!vF%68!uc$N!vF2r!#7z&!sT%sQ!v60N!v6&N!v62t!#7z&!s\%u!v1-o!v10v!#7z&!sO%w!v+-N!#7z0x!sa$w!t:$wf5Q5mQ6bQ6!x]+O2Q:eeS:yO1S:zQ1UQ9HQ1cf0!sD&S:{f=Q!sE%|!#7o'f8O2S:}Q1cf8!sO+~fE!#`@$;0!sO,@O2Q1cf@!}P&S;1fM!sL&!$\T'_f!%&d$fH!sL+3fU!ty0!#8|$Q61eS;4O1S;5!sc,!#eX$fP!sK&S;6f]Q!sL%7!sL,X!sL%X!sL+8fe!sL&9!sL,`!sL%`!sL+:fm!sL$!sI,h!sI%h!sI&fu!sF2p!sF%p!sF'}!sF2x!sF%x!uJ'5f!sB+Q1afz!'7E$;;O2S;<Q1cQ;;Q9qO2S;=O!vQ$!s<+!#LV-!xw$;>O2S;?O2S;@O2g03YdS;AQ;<Q;=!s+$@g03ZMS;B!s4$<Q5mp-0Q;<O2O3Q5iQ1!%L_$cQ1wf!#hg$!#iS$w!#P]$[3Q1cf1f0O2O1i2W1y!sJ$W!sP%S;CQ;;Q;;!#NP%;;O2Q9qQ;?g03[QS;D!t-'!s%/V!t:0!s19V!sS&!s~$g03\7S;E!td+\ZS;FQ1V!tg&4O2i2X1m!sc$Xi2Y1n!s1$Y!vK$WQ7BQ9pQ;>Q!t^9f!t^Ff!t^/Q!tY'Q;FQ1f!tT,!tO%!tJ&!wi$!sW&!wr%GQ9oQ3Mg03]>!$sM%!s|&kQ5k!tI:5j!sj&5kf0O!#jY&2Q4IQ3MQ;GO<OBOBS;HO<O6!#a~0!#ax-!#ar:!#a`,!#o[$!yh%I!#oV+;>O!#oV&;?!#4h';!#yl%S;K!#oN/;>!%Df3;L!#oQ/!zl%M!se%!#oQ$S;N!#h[&!s%-8BQ6sg03]cS;Og03^OS;P!xo%_8S;QQ1wQ4GO2S;RQ!s?+aS;S!s1%`JS;TQ1wQ2k!$\A&;UQ!s]&EO2S;VO3S;W!sb%!s?'!%TN&S;Xg03`kS;Y!su%aTS;Z!x:,[!sW'BO2S;\O3S;]O3S;^!$4L%b=S;_O2!u;+biS;`!t9'S!s+$!t[+HO2S;aO3!tX1FO2S;b!s:'V!s\4DO2S;cO3S;d!#\[%;O!sT']!sq1IO2S;e!sq-!s/%cQ!uS$Q;[Q;XO3S;f!#]N';_!#6|$!#fH$!s9$!$&x+cUS;gQ1w!#yw&f1Q!s6%!s<15!s<:!$'\$5O2S;hO4f5!sA'O4!s4$!s[/!s+%!sW%3O2S;i!sU/!s202!sY64O2S;j!sY;S;kO4O4O4!#sUC!$,C:d3S;l!$,CU}Q!y^+mg03dWS;nQ6~!#hf&6S;o!#rwI!$,}$XO2S;pQ;n!#jD$g03e>S;q!v,$m!sK'1!'SO$2O3!s8&4QO2S;r!#sM-!$-5'!#vVO!$#^B9@!tR-c!|l%s!#k{&;t!sfA;sQ70!#uR/1!,D]&O3S;u!#l;+!u3C!s=9!x/W;uQ!ww3v!wwJV!sf$p!%@f&pO2S;wO3S;x!x,+Q!x$&uQ9BO3S;yQ;sO3S;z!wn+S;{!udC!u6Ar!u60!xe};p!xU+|!#rZX!vN'9NO3!y_$!#|JB!wT$}O7S;~!uP/!zx]!#s~03@O2S<0O3S<1!uR'<2!soA<1!{%1<O3S<!}++7O8!s$'!#t>@i2Z4__x!#>?$Zi2[4__x3!s4$[i2\4__x4!s4$\i2]4__x5!s4$]!s+$Q!#<O5:`g03eaS<!&/?%S<5!#Jr$f2!#M;'f5O2f3!#[-,!#FT'4O2S<6Q1cf4!#FW&9uQ!sr,7!#Qk&af4!{O$!#\7'f3O2f6!sz-!tC%5Q!,TQ$!t/'5O2S<8!s6'af5!$#f$32O2f9O!%$B,_!sD%!wa%!#bJ%<9!-&4%!#?N'!s+;!$$Q&Z!s+$[!s+$\!s+$]!$$i$f0Q3JfHp+01GfGp!$$i$1HfMf=p+01Mp+06Jp+06SO!#v4$!#xJ$!#wHeO4i2^2H!$6;$^i2_2H!%TE$_i2`3H1!#ya$`i2a3H1!yH%ai2b3H2!%Qt$bi2c3H!yb&ci2d3H3!s@%di2e3H3!s@%ei2f3H4!s@%fi2g3H4!s@%gi2h2r!zD%hi2i2q!s2%ii2j3H5!tg%ji2k3H4!%Tn$ki2l3H4!sM%l!sk'm3H4!{>%mi2n2r!t+%ni2o2q!s2%oi2p3H4!uU%pi2q3H4!$%h$qi2r3H4!$&0$r!tr's3H4!uu%si2t2r!t+%ti2u2q!s2%ui2v3H4!tr%vi2w3H3!tr%wi2x3H3!tr%x!s+$ei2y3H3!s`%yi2z2r!tY%zi2{2q!s2%{i2|3H3!s3%|i2}3H3!tr%}i2~3H3!tr%~!s+$di303H3!tr$30i312r!sR$31i322q!s2%2i333H3!tr$33i343H2!tr$34i353H!~_%!t@&ci363H2!tr$36i372r!t?$37i382q!s2%8i393H2!sX$39i3:3H2!t:%:i3;3H2!sM%!zg%bi3<3H2!tr%<i3=2r!xs$3=i3>2q!s2%>i3?3H2!tr%?i3@3H1!tr%@i3A3H1!tr%!zw%ai3B3H1!tr%Bi3C2r!t+%Ci3D2q!s2%Di3E3H1!tr%Ei3F3H1!tr%Fi3G3H1!tG%!|I%`i3H3H1!tM%Hi3I2r!s2%Ii3J2q!s2%Ji3K2H!td%Ki3L2H!tc%Li3M2H!t\%!$$Z$_i3N2H!t<%!$$f$0i3O1q!s7$Oi3P2H!v@%Pi3Q2H!tX%Qi3R2H!u3%R!s[$^i3S1!~$$3SO3O6O8Q2ZQ!$%J-9cQ!$%=04nO1Q4IO4Q!#}G+Q!#}B%4tO3!#O@%UO2e!srD1a!#}u&lO2S<:Q4m!#~b$!t,9!sR&pO2!t51!#}N1q!#~;0rQ97Q!$Pb44qp+024Q9MQ9OQ!$4<~!$4<~!$4<~!$4<N;wO3S<;!#?1'<!#?1A;!$41`4pO2S<=O2S<>Q1cQ<=!$41~!$41~!$41]!|iJn!$0J5!|k%9j!|T>r!$/i36Q!$/3/sQ95Q!$/--!']=%!|h&iQ!$/%%qQ!$/%+qf0O!#Cq$V!|~~!|~~!|~h!|%C;nQ!|Y+!|#E!vy%<=Q<=O3!{f~!{f~!{fS!$3{%9qO2Q9r!s1%!#h]%6SQ1c!sC'S<?!#H,$!s<+;?O2S<@O2Q;AQ6SQ<?!s+$@Q;BQ6SQ6S!#h$%6S!#h$A;C!{Q%!$7'&q!#gY&Q!#cI&!{E~!{E9;IQ;KQ;LQ;N!$R315vf3!$Q#/<AQ5vQ;M!$Q#$S<Bf4!#oB$<CQ;Jp!$RW&5vf9!s^1DQ6af:!sR&E!|I&!$Ro'g!|5$!|I$_!sf&F!sf1FQ6jfG!sf&G!|a&b!sR&L!sR1HQ6mQ;2!|r&eQ4iQ9TQ6pQ9U!#:rE!$RqPC!#;4A!$Q031[O1O3S<I!#;9'J!#TVg!#<2,K!#<2F!#T//!#<4G9HQ1GQ9[!$d@$<L!#Q711!#<K%MO2S<NQ1cQ<M!#Q:2!#3i'p+06WO!#N0$!$R;:<!~0-!s8%!~H%K!s8-!#4$4!#3>$H!s8-!#3b$!%YF-!#4$~!#4$9!s+$S!s+$TO4!#GYI1aQ<:Q4v!#FZEm!#FZAs!#=+0}Q94!#<r/!&M_+!$x}$!s0'p+01L!#=$%!sE-!#94&!$Ir'!#=6~!#=6~!#=6~!#=609BQ;nQ!$ot'!}%AS<O!w'+f0!v{%1!s>$Pf0!w<&YO1!#=@~!#=@~!#=@H!z-,!#=G&!s8/!$#,0!s?'O2S<QQ1c!sc2S<R!#4]$!sC3!#=n$S!#=n$<QQ<R!s+$SQ;B!s/$Q!#=n%<Q!#=nD!|M6!%~<&!tm,!#>'~!#>'`<AQ<BQ!#=_0<DQ6aQ!#=GD<FQ6jQ!#=/0!#<vA!$dp$!s%2Q!#ey11!#{S/!#x0,Q!s;$LO2S<T!s:'!#x0'RQ;\O3S<U!#wr'!sf'!#yy'!#xG$Z!t+$WO2S<VQ!#yy-!#yb'RO3!ss$!#yU/\!sM4eO3!sR$!#y15S<W!#y4+!#x+;6O2S<Xf8!#wE,<Y!#w{78O2S<Zf7!#w{,4!#y9/1!#yh13Q;h!#x5F!#?KB70!#o6+!#pAY!#nr9:O6S<[!s[R;O6S<\!s[R<O6S<]!#qA`!#tM$7C!#w{&!wW$^O3S<_!#qZI=O6S<`O7!s$%!#ty_!tR%2_O2Q;ng03f>S<aQ1wQ<^Q7!$oI+S<b!t5aBQ;nQ<_!su+c!#v3w!$|L$2O2S<dQ9@Q<!$hj'<e!vk;>O6S<f!#wl~!w&%3TO2!t\+g!t\;?O6S<hO7S<i!$#4~!z7$L!t_-j!t_;@O6S<k!y|b7C!$$S/!$2m%<l!tM+m!t,m2!t,+n!t,+o!#M7B!#NFCB!#Lb/S<pO7S<q!#yq+!#yyH!s+$Z!s+$[!s+$\!s+$]i3T4__x6pB013Ti3U4__x7!s4$Ui3V4__x8!s4$V!sV$Q!s+$Ri3W4__p3!s@$Wi3X4__p4!s4$Xi3Y4__p5!s4$Yi3Z4__p!t-%Zi3[4__p!t-%[!#<6P1c!#zZ%Q1Uf9Q1Uf:Q1Uf;!#y]-1fQ1Wf6O2!#yd&<O!'0G&!#Eg$9Q2Lf7!%iz-!s?&3!sb&8O!,Z%&GQ22f9O2!$FU$!#zy&;O2fB!s7/9O2S<rfDO!${s$W!s7%sQ<sQ1UQ<rQ1cf!#zpK!#{0Y3T!s+$U!s+$V!#{B$!s+$R!s8$W!s+$X!s+$Y!s+$!sn$3[f0Q9LQ!%~K$!#Ry$tQ29Q3IQ34Q33Q1`Q2Kp+06^O!$O&,!$pd+!$qb&!$Ms$!$VB'!$Rz'H!sb&p+05Op+05_p+06!s<$Jp+06Qp+06!#SX$!-`l+D2O!#Hl$!#Sd~!#Sd~!#Sd~!#Sd'!#SC%dO2S<uQ4p!#SoE|!#SoA}!#So/91Q93!#So-!&}R,!#JH$!s0'p+01M!#So&!sE,!#So'!$uW&!#So~!#So~!#SoQ<OQ!#RI$!un$!#RI~!#RI~!#RIL!x`+!#RI'!s8-!#RI0!s?'O2S<vQ1c!sc2S<w!#RI%!sC2!#RI$x!#RI%vQ<w!s+$xQ;B!s/$v!#RI&v!#RIE!{#5!#RI&!tm,!#RI~!#RI~!#RIsQ!#hAW<q!#A+'<q!#ezMcf0!&ms$<y!xw%9JQ1cf1!s;&z!#ef2!wy&!#9X$6>!#el~!#el~!#el~!#el3uQ5\!#8{D90!#8{@91!#8{0!%W^'p+0!$V>$!%+a%|O2!s1&!sy$!so52O4eg03faS<{!st%O2O6!s$3g03gBS<|!#:O/!%Y<$hQ9:O3O4S<}eQ<}g03hO!s?$!t6'7Q9fO3!sU&92!s/'!%Y}'!%ZX'!%[k'!%\6'!%\H'q!sA4h!%ZH+!s$3S<~f0O4Q!t}+7Q9fQ<~O4S=0eQ=0g03icS=1!w@$!-:i%69Q2iO2S=!-`X769Q3ZO2S=3Q3\O3S=4!sG6^O2S=5Q3bO3S=6!sG6eO2S=7Q3hO3S=8!sG6jO2S=9Q3kO3S=:!sG6nO2S=;Q3rO3S=<!sG6tO2S==Q3vO3S=>!sG6zO2S=?Q3{O3S=@!sG6}O2S=AQ41O3S=B!sG6SO2S=CQ3YO3S=DQ4!vT$EO2S=FO2S=GO2S=HO2S=IO2S=JO2S=KO2S=LO2p+04aQ=1Q=4Q=L!'32$=1Q=6Q=Kp+04Y!s4$8Q=Jp+04U!s4$:Q=Ip+04Q!s4$<Q=Hp+04M!s4$>Q=Gp+04I!s4$@Q=Fp+04E!s4$BQ=Ep+04D!s4$DQ4ip!'RG$c!$Vz$!s$1!u^,=2Q2jQ!%;9'9!%;9~!%;9Z7!%;917!%;917!%;917O!%;9T7!%;9'7!%;9'7O!%;9,7!%;9-=MQ8JQ8lQ8eQ2nO1O2S=NO2O!/0O,=Q=3!vy&=MQ8eQ3[O1S=O!sL45!sL-!%h{&3`!sz%P!sT47!sT7!,$N$=Q!sT49!sT-o!sD4;!sr7q!sr%R!sT4=!sT7!,$i$=S!sT4?!sT7:!sT%T!sT4A!sT64!,\9$=U!sT4C!t&7W!sT%V!sT&!+YI4O2O2S=WeQ=Weg03j>Q=M!{Y&BQ7;!$]f$kLS=XO2S=YQ!'<T$=XQ1WQ=NO4Q8BQ!s=/3MQ=O!s=6]Q=P!s=6dQ=Q!s=6iQ8o!s=6mQ=R!s=6sQ=S!s=6yQ=T!s=6|Q=U!s=5!&a4&=VO4Q6rQ=Y!|59S=ZO3S=[eQ=[Q=!$sm$`Q1c!#T,$]O2S=\!#WA%!#HA%!'Yy%S=]!sM$2s!/n0$S=^O2S=_!sQ&34Q1c!&I},!sH$`O2S=a!ss'k!sH$j!sH0bO2S=c!sH'n!sH$m!sH0dO2S=e!sH'r!sH$q!sH0fO2S=g!sH'!/mT$!&J6+!sI$hO2S=i!uL/!+bQ,2S=j!s[$!#W:+!-}Z$6O1O1S=kO2S=lO2S=m!sh1D!sh-!u1%D!sh27!sh%oO2S=!vb$q!sh1Hp+068!sh%r!#wA+8O1Q!s[%sO2S=t!s[1I!s[-u!#LS+8O!#Fb%=vO2S=w!s[0!#6Q$!s[&xQ1c!s8,!t8&yO2S=z!s[1Q!s[-{!s[$Q!s[1|O2S=}!#<,%~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2!zB$`Q=!$J#~!$J#CW!#T~5Z!#T~5]!#T~5`!#T~5c!#T~29GQ9Kf0Q!%oo+UO!%oo~!%oo~!%ooC!x86!w~/!xD6!x8~!x8S5vfH!$;V/>:Q6pfI!$<&$>;!%gw%!xP+m!xP$;!%gSu<JO7S><!$m0I!#lP$!$;]'>=!%emH!%e\-<LO2S>>!#S4$1]O2S>?!#gd3Qf0!%e8+!{+DL!yL-!{+~!{+wO4Q=1Q=_Q>9!s/$]Q=^!#4R~!#4R~!#4RF!{$s!$#4E!%dz%_O2!s704MO2!sB'`O2O3!$#>%!$8J'9EO7S>@!#ul+C!{SRQ1GQ5af0O!/fu$>AQ!&$U6f0Q1^!&i#$+06V!#7W~!#7W~!#7W~!#7W~!#7WI>:Q6pQ!#7?>!s%D!#7`r!s@;Z!$0}Q5O6S>B!s[R6O6S>C!s[;;}!suR8O6S>D!s[R9O6S>!u~<!$4Z<!$4?<!$3|<<`!s@<f!#;zC!$3u-!s$;!#3m'!#<BKB012RpB013W!s+$X!s+$Y!s+$Z!s+$[i3\4__p!$%M$\i3]4__p!sl$3]i3^5__p10!s5$^i3_!s5$1!s5$_i3`!s5$2!s5$`!{FK!%|V%f2Q1Uf3Q1Uf4Q1Uf5Q1Uf6Q1Uf7Q1Uf8!$%N4f<!$g#$3!#T#5!s$'Q!#>g6!#~{F!s+$\!s+$!$#k$^!s+$_!s+$`f0Q3DQ3=Q3<Q1rQ37Q1nQ36Q1kQ35!$#E'!#7H&5]O!#5D$!#?s~!#?s~!#?sDaQ>8Q=1Q34Q=`!#?s~!#?s~!#?s~!#?sW!$B{$!#?E0!#?B^c!&@~%f1O2!#??;i!$-w++06T!#?C~!#?C~!#?C~!#?C~!#?Cz!xr$!$NCH!$N85a!$NA,!s/%b!$MU%S>F!s,%G!$NQ&!$M8'!$M3=!%Fz2<ZO4S>Hf9!%F85<X!s=/S>I!$Lz,!st79!$Mg%9O2S>JO4!s{03!sS24!$NB/7O2S>K!t=1L!%G3I!#>w~!#>w&!#L%E9BQ!$Kv3S>MQ<f!$K^h!t3%!$G`$lO2S>N!$Cg&NO2S>O!tI%!$Jp+>P!t>`!$G?$>O!su+Q!$HM~Q1wQ2zO2S>R!#6r&!s^@>R!tl$!&Ih&O7S>S!tnC!$J_[;|Q!$IgF!$I&D!$HE,>=O8S>TO8S>U!$GUdpB013T!s+$U!s+$Vi3a4__x!#Dn$!'t1$!#E\B!#4hO!$Fk:0!$F/%4O2S>V!$Fn4!sL%8f9O!%][$Wf5O2S>W!sA&_f:O2S>XQ!$E{%Gf9f:!s_%UQ<rfA!s0%:}fC!$FX'8O2S>YQ>Y!%g2$!+$$+!s+%S>Z!$FMz3ap!#FVE!$FM$<t!$F?0Qp+06\O1!#k<%!s0$O!s0'!$FS4!$FJ:!#>p+5]p+06?p+06@p+06Ap!$FI&U!$FD/!#>%$!#G8~!#G8~!#G8DcQ>7Q=1Q1kQ=b!#mY~!#mY~!#mYG!#G5W!$V6F!#Fv'!#FqLS>[!~u$!}H$0!#Fd3S>\f!+x5+!zN%!$;^/!#^|~!#^|~!#^|~!#^|~!#^|s!#8x;!$n#2!#FY@!s/%V!#Fb%!$18%!#F\Y4Q>KO4!$lq-!$ln+hf3!#EB-]!#FYA8!#GO%^!st08!sL5Y!#F3`!#^F~!#^F0!s@:>MQ<h!#^&7!u@:!#E=D!#DhD!#CBD!u>;g!#BxG!sd;!$fb;AO6S>_!#`w-TO8O8S>`!#C-r!#BxGB013!sn$3\!}5T!#`Q<!#C92!/^Q$32O2S>af=!#`\/!sP%7!#BJ$bQ>VO2Q<r!#Bi$Q1G!#CW$!#Bz'!$bh/7O2S>c!$bh,!s7$dQ1cf7!#C33!#C&t!#bTN!#C0+H!#b01!#C6Y!#C,'j!#C,I!#C#~!#C#~!#C#NeQ>6Q=1Q1nQ=d!#C#~!#C#~!#C#G>[Q!#A-$m!#A-'HD!#A-~!#A-~!#A-~!#A-~!#A-~!#7$>!#A-2b!%/P/<VQ;V!%/1,!#@pD!#?K&2Q!#@<&k!#?N[!#xB<!#x#<!#wd~!#wdH!#_kH!%+|12^O2S>eO3S>f!%+|2!#`%+!#@|J!thW71Q9@Q>e!tD+h!#??-`!#?4`!#>zOB013!#?j$^!s+$_!{;T!#xnGQ>a!#[8+!#?%+!#>O$!$Js$f4O2f>!#>e-6!$zq+<8!#?$$G!#[e'gQ1cf5!#>lH!%v=C!#>NL!s+$!#y|/!#>`'2=Q3G!#ys7!#>K,D!#Z[?!#>K'N!#ZH2O!#7V$!#>A~!#>A~!#>ADgQ>5Q=1Q1rQ=f!$Hu~!$Hu~!$HuO<!+g=+!x\$!#x+~!#x+~!#x+~!#x+~!#x+kQ!$8$q!#:sH!&1b%:!&;4$@!$He+!$3SV!$1u-!#Oh%3:O!1Gg&Q!$Hq:r!{$P!#4S~!#4S~!#4S+iQ>!s/$1uQ=hp+04j!$@d~!$@d~!$@dj!#>R9!#Fp3>G!#`AL!#^z,XO4f2Q>^!#_r3!sJ,>KO4S>h!$#4';h!%N&-S>i!#_c~!#_c~!s@%h!s@<k!#He;_!#3c;!#]r8BO6!sXRC!sX=!#4lH!$$6%MO2S>j!%NQIDO6!#Hk2!#HqH!$%|LwO2S>k!s4'8O2S>l!tl%>j!#oh3!#J-l!$&8%l!uwBEO6!ucb!t7&k!uB~!uB%!#N$%y!%Lm+>m!uM;F!uMG!tY:;|!s|;G!s|0!$&1xp!#N,dB013`i3b5__p1!%K,$bi3c!s5$!%K-$c!#7-e!#fq=f=Q1Uf>Q1Uf?Q1Uf@Q1UfA!#g2,f5!$':&B!#O$2!#O-&GQ>bf6!$&q'E!#g1,!&i|$!s0$JO2Q!$&X|!$J&f!s+$b!s+$c!#O>+FQ3F!$J<@Q2CQ2@Q1{!#AF+!$&{9!$s9&!#OP'Kp+06Lp+06Mp!$&|8!#?i$!#B3~!#B3~!#B3DmQ>3!s/$jQ=l!$K6~!$K6~!$K6~!$K6W!%`'$!$K6lGQ22!$K6B29!#oT,+06O!#R1~!#R1~!#R1W!zf~!zf~!zf~!zf'!#R1CBQ9@!%h#&8O2S>n!#R%4!shC!'f7'=k!#?Z'!#R[Vf0!tR$O2!$tP$=k!%HY0!{R,3!{R~!{R~!{RV!#7N%qQ>2!s/$nQ=p!#7N~!#7N~!#7N~!#7NW!#ly$!#7Nn!#jn&!#7SB=!#h\,+06N!#7S~!#7S~!#7S~!#7S~!#7S~!#7S~!#7S,<!#6i+!#7PVo!#P+,o!#7SZ<!#7S,o!#7S::!{R~!{R~!{RV!#7S%tQ>1!s/$rQ=s!{f~!{f~!{fL!#RZ><W!$Cb>h!&0q/!&1@0>Kf6!sC-!&163iO4S>p!%aWC!&'ZC!&',[<eQ>E!$@8\gQ<[O7S>q!sg[jQ<\O7S>r!uXD!$]\N9C!$AM$s!#ZLr!#ZF1!yMA2HQ1wf6Q2Lf4!+g-/>t!sB&1Q>WO3S>u!#M4+6!&w[$!#X<%;O2S>vQ1UQ>cf=O2S>wQ>d!s%$c!#XRI!#XXS!#XR0!#Wh+9!%z|%!$[OPH!sY&p+06Fp!%zn&O!#WM9!#4d$!#>|~!#>|~!#>|~!#>|~!#>|d!{m?!&B02!&AB$!'>p'!2IE&O2!&B7$<U!&Ay8e!&An:!#7B'!#6G~!#6GC>!#A%A<^Q9@Q!#QK6!t6:!#6RD!#63q>o!#63$x!#63~!#63C>tQ>u!#h4%Gf6!#Tz%yO2Q>vQ!#5T'1cf7!#C00000S>z!#5R4S>{!#5at3!#5a~!#5a~!#5a~!#5aJ!#E3%wQ>0!s/$uQ=v!$6j~!$6j~!$6jO!%]V'\!%]V%!s5,p+06<!#SB~!#SB~!#SB~!#SB~!#SB~!#SB_<p!#8m,<p!%X-UyO2Q<z!#Q}71!%e1,!21,%!zD~!zD~!zDT!#4#%zQ=~!s/$xQ=y!#Bv~!#Bv~!#BvLQ!#Bp;OQ>F!$o&Z6!$5m$!#R;-2!s2-!&\I4!$5Y_!$,eF!%0B&S>|!sVA>N!#d[/!#R[[>mQ>D!$,J^!#T#/!#Qb&!#BQb!#BK'!#BB;UQ<8Q1Gf5f0!$R_&<8f7!s0+9O2Q>gQ>gQ<8!#Pfh2!+K<+!#Aw%!$hp3!#Aj9!$iK'p!%+h=!#3W$!#PC~!#PC~!#PC~!#PC~!#PC~!#PC'O!$}'<!$c5'b!$c5'O3S>}!#5$@!%Bu$2O2!$|E?5!$}8$!#`f-!$C`&<X!$C`0~O!&jPb!$?u'!%@z&>f!$;`I!%@J[!#QcB>e!#Qc/S?0!#5|^<[!#5|^<\!#5|-!#QS~!#QSD!$:'&6O2!$yb$>cQ!#PnyQp!#PnR!#6&/!$wo+!#Pn~!#Pn~!#Pnb}Q4i!s/${Q=|p+05\!#6M~!#6M~!#6Me!%4^7>}!%42N>h!%3x1!#Ct4!sO&H!sO03Q!#5zk>OQ9B!#5zQ!#4E:!#DSG!%P5'!#p0\[Q!#6;a\!#6;_]!#6;~!$KC8!zHD!%1'&0!#6D&1UQ>cQ1G!%1?$!s7$f:Q>y!#om'!,WD%>cf>O2Q!#`u6!#7&\!$I/6!#70/!%L6^!#7m'!#7:'A!#7:>!#5T$!#7:~!#7:~!#7:@!&NG8O!&NM'!$vp&g03lZS?1!&NO%:!&NO~!&NOZ8!&NO18!&NO18!&NO18O!&NOT8!&NO'8!&NO'8O!&NO,8!&NO-?2Q8cO2S?3O2Q1cQ?3!$jU&!&@5-?1Q?2Q8kO2S?4!sO&4!sO>tO2S?5!sO&5!sO>uO2S?6!sO&6!sO>vO2S?!+\'%?7!sO>wO2S?!+Yq%?8!sO>xO2S?!'t;%?9!sO>yO2S?:!sO&:!$C%$!sO8zO2S?!+Ui%?;!$3$$!sO8{O2S?<!sO&<!sO>~O2S?=!sO&=!&z=%!sO64AQ8~O1S?>O2S??!sW&?!t$=4AQ?>O1S?@O2S?A!sW&A!sW'!&Ok8!s$%S?BeQ?Beg03md!tt$BQ7;!+;5$O2S?CQ5c!+;C%8cQ1]!&M_$!s=0k!s=9t!s=9u!s=9v!s=9w!s=9x!s=9yQ=kO4S?D!s@4zQ=oO4S?E!s@4{!s@&F!s@4~Q2U!t35?>!sW&G!s@4@!s@&HQ6rQ?CO1S?I!~G=S?JO2S?KeQ?KQ=1Q1!$Ak'_!~],:!~]+:!~]+:!~]/:O1O1S?LQ4Bf0O6S?M!xl&!-j|$0O1S?NO!'h@&2S?O!t4$!t:O?L!'eg&!t0%!,/w%?P!$;7%!t$'Q!t$XC!s{%R!s{&R!s{2S!s{XD!s{%!-_%%?TQ!uz1U!&N?$?VO2S?WO2!&XC$o3S?X!t',f0!&FQ%2!tN/g040QS?Y!sN1S?Z!t9&Z!t90eQ?OeQ=1Q?QQ?W!t5$41iS?[!u0,!t5<3GS?\!sN1S?]!t5&]!vE0eQ?Q!t5%SQ?V!zJ$[!v0,!t09Q?\!sI1S?^!t'&^!t'3S!t'%UQ4i!t'$XQ?L!s|;Y!sB&S?_!su&_!v13Ue!#>E,!xN2g044_S?`!#>6%<!#>6~!#>6Z:!#>61:!#>61:!#>61:!#>6U!{D=!#>&'a!~R%3S?b!w0&b!w00!|H3?`Q?a!~%-3S?c!s_&c!x`0!s_:C!sZ%d!sZ&d!sZGD!sZ%e!sZ&e!to1!#:7+S?feQ?feg045j!xj&;!xj~!xj\9!xj29!xj29!xj29!xjV9!xj+9!xj+9!#8C-9!#Cz,Q!#9|14BQ?N!s=6!,T0%2<!sB6C!s=9D!sp%!#:c,2S?geQ?gQ=1g0479S?h!&vl%;Q?aQ5cg048GS?iQ2sg049SS?jQ!,WP$!&`o$!2kn%?kO3S?lQ2vO4S?mO4S?nQ1UQ!su3Q!sp$Q?jQ!,W6%xO3S?o!s^&pO4S?q!s^BnQ3@Q!t>%r!s^&sO4S?t!s^B!,Vo$_O3S?u!s^&!s'$w!#92%xO2S?y!&_v%!{Y$!-'i$5]!+p|$?!+[n%?{O!%\O%Q?zQ?kO2!&bS$?|!#\wS5p!t+'!t@&5]!-q$-?!''1-000!#]OnZ!#]O5]!#]O5`!#]O5cQ!%1V%mQ>;!#]O%fQ!&\%$N!&\%-Q6pfOQ6dO1!#zU8!$&;2!#kt0!s63!$MY'j!%j'-O4O4S?}!#yxC!#]4U!+EW-;pQ9]O3S?!+I'J!t$F!+MS'!sr,CO8S@0!+Op[>mQ>C!#\G^;}!sdE!$>|,<2!#\e$S@1!#\jY!#zu=!}:&f2!'0:$!|#,f2O2S@!|%&S@!+G@,<6f5O2!s0&!,,s%!&'d$!su,4!-Ba%!#\O4S@4!#\XE!#{;2!#{18?zfLp+06Tp+06X!%M>%!#[H$:!#Y>,!#YJ$=!#Yb,>!s8-!#[N~!#[No!s+$SQ9s!#6+'@5!,->,]!,$R+?z!,->%!sN'!+KN,S@7Q9y!sA,8!,$X/@!#W-%@6!+L]%!s['9Q9|!s[,:!,$^/!s[%GQ@6!+rW0@;Q:1!s[,<!,$B+?z!+rV-@=Q:4!sN,>!sN,@6Q5]!sN,?!s_$!s=$1wQ:FQ:JQ:KQ:LQ:MQ:OQ:PQ:QQ:RQ!+}M1:TQ:VQ:WQ:XQ:YQ:ZQ:[Q:\Q:]Q!+zN1:_Q:cQ:dQ:fQ:gQ:iQ:jQ:kQ:lQ!+v{1:nQ:pQ:qQ:rQ:sQ:tQ:uQ:vQ:wQ!+tL0Q:zQ:{Q:|Q:~Q;0Q;1Q;2Q;3Q;5Q;!+iC_!#gT5!#ng2c!$O_0!+e-'CO2S@@O3Q!+fJ$!#o01S@A!#8}I3!#95:!s+%i!#9;-!#9G2O4S@B!%c3ZtQ>BO7S@C!#7,C!s=9!+]bJ?~Q;nQ!+],,!#9'ZCQ!+ZJ/!$$dH!$k,$?k!%OI'!+cM+S@D!#nJU!#n+CUQ@2f3O2S@EQ!+X+-3Q5\O!+X+,2O2f4O2S@FO!#8i+f6!#3P&af3!+Wo,7O2!#CU&f3!#CT+!~5'G!#8t1!#8e6!#my23J!',#$f\Q4rO2f\p,1Sf]f;fbp+05nO9S@!#72$:i3d7__sat!+P2%di3e!s7&!+N\$ei3f!s7&!vh$3fi3g!s7&!vs$3gi3h!s7&!v~$3hi3i!s7&!+NO$ii3j!s7%!+RG%ji3k!s7&!+Mj$ki3l!s7&!+N/$li3m!s7&!+NL$m!t~$^!s+$_!s8$!u8$3E!s+$?!s+$!t^%!tS%!#8r$b!s2$<!sJ-@!s+$=!s+$>!s+$!#9n$a!s2$B!sz-F!s+$C!s+$Di3n3H1!tY%n!s+$!#:}$`!s2$!tY%K!s+$I!s+$J!s+$Li3o2H!te%o!s+$!#:S$!u7%!#:Y$!v0%O!s+$P!s+$Q!s+$!+Pu%!s2$SQ?|e!#X#%!#J7&9eQ?aQ8gO2S@I!-Zs'GQ1aQ@I!y^,O2eg04:_S@JQ?aQ?lO2eQ2sp-0g04;jS@K!#Kh&mO3g04<GS@L!#L1,g04=QS@M!sL-S@NO4Q!sv%@NO2n010!s#$20101eQ?n!#Z{$qQ?y!#L:+4n!tn%4y!$Pq$!$%j~!$%jAY!#KA5\!#KA5_!#KA5b!$%j5e!$%j4Q!$N8W!&vO,!#J6K!#5`'4mO2O3S@O!%2>V>A!#Ev+1!sq%2!#3z3!&w51X!$Un~!$Un~!$Un~!$Und!z\~!z\a!$Un<!%&2E!%eW6!#=~N4x!#=~5!%&2W!#wo&!,nQ%4x!#<`/!{U3GQ5!1GJ$!/tw%!{_~!{_~!{_L!#9[8lO2S@P!~u&!#9[&P!vY,O2e!#8^%?o!#9V'Q!#9Q+pO3Q!#9L/Q!#9G+pO3S@Q!#9G+Q!#9G5q!#9G$tQ?x!#9G,t!tZ+4s!#^E,@R!}t~!}t~!}tL!#][B!#\z~;x!#[x2!#[s/!#Y|~2!'u5$2Q!#Yf'!#X|m4sfDp!'y|1!#X|/!#:}~!#:}~!#:}89tQ9xQ9zQ9{Q9}Q:0Q:2Q:3Q:5Q!,e{1!#VG~!#VG~!#VG~!#UX,!#TSD!#T4D!,1B,!#Qnw!#Qd34pO2Q!#QS,!#PsTQ!#PN&pB213d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$!#O8~!#O8E!s+$!#O1M!s+$!#O'`@R!#O'9nO2S@S!#O'1S!#O'/!#<N&r!#<N6s!#<N=sO3S@T!#<N+T!#<N5t!#<N$wQ!$QP$6SQ1GQ4`!#Ng~!#Ng~!#Ng~!#Ng$!-H/,<K!#E^O9IQ<N!#EA7!'VW+W!#Mo~!#Mo~!#Mo~!#Mo~!#Mo~!#MoE!'UxK!#M%1_!#M%`>>!#Ls+_!#Ls?`!zX~!zX~!zXP!#7@8dO2S@U!#EP&!#7@%U!vN,!#7@,u!#7@6v!#7@=vO3S@V!#7@+V!#7@5w!$:7-g04=n!sr/!$G@$!su$O2S@WQ?mQ8BQ@WQ?p!s/'s!s/'vQ6rQ@W!$2T+S@XO4S@YeQ@YQ8=Q7;Q7;Q=XQ1wO2S@ZQ5jO2S@[Q@[Q7;Q!s7$p-0f0!sM+p-0f1g04?=S@\!-id%5cQ1=Q5j!+?G+!$6:$B!$6:~!$6:Z@!$6:1@!$6:1@!$6:1@O!$6:T@!$6:'@!$6:'@!$6:-@!$6:,f1O2f0O2O1f!,bu$3p1si3q1kn200112W00012113p13q!s:&6!s:&2W12Y!~A$6S@]Q5c!wz%Q5c!wu%!$5N$O4!,-L+S@^!y5$[!sS7lQ4mO4Q4IO4S@_!sN=n!s{4`!s{@v!s{+a!sN=dQ4p!sN+b!sN?5\!sN+c!{I$[O1S@dO3S@eO3S@fO3S@gO3S@hO3S@ig04@HS@j!zn'3Q7pQ?{!$:-'5k!uA+1S@kfC!+=n%@kO2S@!%|r~!%|rC!$5Jc!#:`1f!#:`1!#:Z3!#z2%!#:_'!#:=?!%ks$7!,R4&!#:$:Q1!4bi,!%V;&!-Z~~!-Z~~!-Z~E@mQ::Q:<Q:=Q:>Q:?Q:@Q:AQ:BQ:CQ!-/h1@5Q@7Q@8Q@9Q@:Q@;Q@<Q@=Q@>Q!$'h19sQ!/F9&@n!$-i+7n!$-i+7o!$-i$!sN+o!$-i-pQ9y!sA,q!$-i0o!$-i%o!$-i1rQ9|!s[,s!$-i0o!$-i%o!$-i1tQ:1!s[,u!$-A+7!,zA/@vQ:4!sN,w!$-i,oQ7n!sN,x!s_$!s=$!#WH~!#WH~!#WH3;7Q;8Q;9Q;:!#WTdQ1w!s%<!%W\8UQ<T!+r[+!,mK7X!#:~'!,m=:8MO2!s`-!s/%d!s/&@@Q!,m5+!%X<+!'-+MWQ;]!se0!$0c+O3S@y!$xr7!$0K8!s<'9Q>L!'Lf0!',nA4Q>I!sW$!sI0h!'MP/!st13!tG:!s6%<Z!sU29!sO:>J!sO1!$2C&z!#fjY!,m7J>e!,g}3!,m#&30O!,lz+11Q2!-NS$@{!,m#,S@|!$23Y<\!#L{A!tR%VO2S@}Q70!$Ec+O7S@~!$4i~1wQ!+si$!$~<%e!,h'$71O3!,kJ5<lO3Q@}!v3/A0!v3Z!#~TF!v6$4{O2SA!#<y'!s^@A1!v]3A2!v]~!vW1]!vR9nO3QA1O3SA!,sc~!,sc34K!{%$A4!vW'!%$6/!v&y!|p0yQA4!,vNM!t#@@{!,q[9!vFV<1!$,H+<nQ<0O3SA5!yuH!s[%A5!|-%!sl,1!s/'!+}D$l!%/i$7!#Mo$!zI'!$N\%A6!%+Px!'Sp1!#<'C!,oF'4Q!,oF'9O2f5!#B7,A7!&Om%cf!-S`&SA8!#kI+2LQ1af6!$=Y$!/^X+!$><'5O2f:!sv/9Q!+r`,!sw':!#lB/8!$?$16O2f;O2SA;!$?$,Q>Xf?O2!s_+f:!sW,7!'UK%!,p_0;!,p_/af8!$\/$A<Q1af9!s3&=!#Xg'A=!uF1!sN$Q2Lf:f8!ub/!s$%!#n21!ua$>!s;5!s+2!#x7<!'UJGf0Q1cfl!ve$!#Fj$f^O2fCf^feflfBp,1Sf_fffmfHf=fdf<fkf;frp+066OCSA!#Ip$!#Kn$!#Jl]!#oL/!$@t$!#_@$|!s+$v!s+$!0Iy$z!s+${!s+$!,ov%!s+$m!sJ-!,hL$!$AB$!'4\$!,oN%!s+$s!sz-w!sJ$!#pf,!,n~&!s+$y!s+$!tR%}!sJ$!#pf,!,nV&!s8$!,n0%!s+$!$D%$!#pf-!,n-%!s2$!$C}$!uZ%!#s6$!#pf-!#r4?!#pf/!#r4;O:Q!#\lC=!#\l~!#\lZ;!#\l1;!#\l1;!#\l1;O!#\lT;!#\l';!#\l';!#\l-;!%0|-A@!-l`8O2SAAeQ!s&'8=Q@[Q@]Q@_Q@hQ!#YB'7_Q3C!-ju%9of!-@<&9oO2SAB!#Y0~!#Y0~!#Y0~!#Y0-;m!#Y0M3M!#Y'~!#Y'~!#Y'GAC!yD~!yD~!yDJ!#s,A!#C#V!#KW$!'$H'CO2SADO3SAEQ9@Q!$IL'!#C2F@OQ;m!#C2-AEQ!sr%F!#Bw'!#Bd@Q1!$|g&2Lf0!t\&!'%1%4mO2SAH!#>t+H!{3$!s1$G!sQ&I!#>_%!,^,%2sp!,sY~!,sY~!,sYG!#:]=A@!$Au$AJ!,}9-O2SAKeQ!s&'!#76+`Q@gQ!#iR14t!#iR'@kfCQ@lQ!#brO!$8;L@nQ@pQ@qQ@rQ@sQ@tQ@uQ@vQ@wQ!#`C~!#`C~!#`C~!#`CL!#]s,!#[8D!#YiD!#XmD!#WHD!#Uz~!#Uz0;w!#Uz$!#Ua6!#P#~!#P#NA7QA8QA9Q!#NW34pO2Q!#NF,!#LR~!#LR$Q!#Kk~!#Kk~!#Kk~!#Kk~!#KkdA@!-+\8O2SALeQ!s&'!#86+aQ@f!#HF3w!#HF'ABQ!#Ax~!#Ax~!#Ax~!#Ax?!#A_$!$5z2vO2O3SAM!#^%NM!#Au'!#AgU!#A]'vO2SAN!#A]+!-rN$Q!#AR~!#AR~!#ARrAJ!,w~-O2SAOeQ!s&'!|7,bQ@e!|7+p,!-?$&!|8&s!|8~!|8~!|8~!|8&!->EB!#f9%;!#JG+!->PQ<!$>{%Q<=!{>%!->D~!->D~!->DY!#8[AdO2SAP!,SW-O2SAQeQ!s&'!{H,cQ@d!{H4!,S+$!{H~!{H~!{H~!{H-!/SrC!#8W$^!{H\9a!{H&9`!{H~!{H~!{HzAP!,Iq-O2SAReQ!s&'<{!{=%!,HK0g04AYSAS!sw&A@!$=f%@^Q@iO3SATO3SAUeQA!/'I$t!$=[$AVQAT!,eJ$AVg04BeSAWQ1Jg04D2SAXQ4A!s%Q?@O1SAYO1!s$?SAZQ74Q8BQ2sQ2v!s/374Q6rQ2!$-5%O3SA[Q8BQ1?Q=XO1Q9gQ=X!/QY,A\!sD6p!$/_$!s<'!sJ8m!sJ1!s<&|!s<790!$/r$!s<&!#h+0SA]g04EMSA^Q2bQ=ZQ?JQ7:Q!#jk~!#jkV<!#jk1<!#jk1<!#jk1<O!#jkEO2Q@XO5O7Q!yy%_dQA_g04F_p,2fxQ1JQAXQAZQA[QA]!v;&@Xp+06?!v=~!v=V=!v=2=!v=2=!v=2=!v=GSA`Q8C!#n'+=!#n''=!#n''=!#n'-=!#n''Q!3\H&6>Q2eg04H0Q8eQ2fO1SAaQ8B!zm$K!003%!s4$=V!s/'N!sF-D!sF+8KQ4E!s40F!s40G!s40H!s~,O!s/'P!sF'm!s/'|!s/&90!sa,8P!so/8Q!s40R!s40S!s40T!s40U!s4,f!s=-W!sK0X!s40Y!s4,JQ8gQ8o!~,%=XQ=R!s/'S!s/'T!s/'U!si-_!sw0`!s40a!s40b!xp%!~p$3!s$aQ6rg04I?SAbO1QAYQ!%tG2!1$6$2!s%Z3>!#78@!s$'SAcO1SAd!%vf5kQ!s=8t!s=9u!s=9v!s=9w!s=9x!s=/!%x/'!%wv'!%we7!vD%Ac!uD%e!se,!%wa&?H!s\34BQ!sO-!%dl3!sB8C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=88L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!&#m>!s$c!tB$iQ?l!s/'o!s/'r!s/'uQ6rQ?i!#5p+Q6r!$dy%?iO2!#68$?i!#6N$7;Q@[Q=XO2SAfQ5c!s4%Q@cQ90!uX%!s=0bQ8|!s=6aQ8m!s=6`!0Dp+!sB4_Q8p!s=6^!sY-6rQAf!#8/19SAgQ<~!#I4&mQ7;g04JKSAhQ6t!,h;$2SAiQ5cQ!s9,Q!s[$O4SAj!#HA%ig04KZ!#AZ+74!#A]%!#Dx4A`!#BH%SAkQ!,iG&8QAjO3dQ75g04LaSAlQ16f0O1Q16f1O1Q!,[?%6f2O1f1f0!/sL+4M?SAmf3f2O2Q!s/$!'3#$An!$:>-QAm!2gA%!s/$!$KU$!sx%3O1!sA$!$<3'oQA!/sL$6f4O1!t$$!sB&g04Mif2!tO%f0n20!$kK&12!s-%0i3r2b!,0|$ri3s2b!,1?$!/tt$YSApQ!uR4AopB113r!s+$spB1!sO$qf0Q1<Q2dQ2jQ2bO1SAr!$03%2b!-2|&QAm!sK%!uO$Q1<QArO2O3d!0-J$3@f6f5f4f3f2Q9nQAVQAT!s+$!#Mv&!$5I$@!$5I~!$5IZ>!s6,I!s61!#FE$!s6-Q!s6'!$5IR>!#FD'>!#FD'>!#FD-!#?U$!$5I&sf0O3i3t1l!xC$tf1QAW!{\7kO7f0O6ON!0ZH-g04NMSAtQAsg04OXQAgO1SAu!{4$1UQ2rQ2HQ2sQ!6,Z$4Pbg04R0Q=Zg04S>O2QAuO2O2Q2vO3SA!$`U$!0ZM,Bf!0ZM3!tD%TGSAw!$rk%?QAsQAgO4!0[~:@!#Hz%?!0[~3jQ9e!u2%UQ!u2&xO2O1g04VYSAyQAs!s_$g04Wf!sG&zO3!0\W%!$CP&!0\&$!0]X/At!zF&A!zF~!zF\?!zF2?!zF2?!zF2?!zFV?!zF+?!zF+?!zF/?!zF0{Q!yL0!xy5C!xy8Q!xt+@QA{!xt@!0x7%6@!xt:{Q!xj%QAyQA{!sy&!x[9!0c3F!3QV%6!3QV86!3QVE6!3QVD!z'2C!z'~!z'\A!z'2A!z'2A!z'2A!z'VA!z'+A!z'+A!z'/A!z'0|!z'CE!z'BBQA|!z'@!2Ma%6B!z':|!z'/|!sy&!z'3!xJ0D!xJ~!xJ\B!xJ2B!xJ2B!xJ2B!xJVB!xJ+B!xJ+B!xJ/B!xJ0}QAuf1!xJ6h!#A~$!xP&F!xPBCQA}!xP@D!xP&C!xP11!xP'}!xP/}!sy&!xP1!#3MF!3VM%6!3VM86!3VME6!3VMD!y{+F!y{~!y{\D!y{2D!y{2D!y{2D!y{VD!y{+D!y{+D!y{/D!y{-QAuf3!yx86!yx-I!yxBF!w:&G!w:~!w:\E!w:2E!w:2E!w:2E!w:VE!w:+E!w:+E!w:/E!~70~!}E@G!|6&F!|614!}E'~!}E/~!sP%!}E3!x>57!x>-J!x>B!#K@&H!x>~!x>\F!x>2F!x>2F!x>2F!x>VF!x>+F!x>+F!x>/F!x>/B0!x>@!2\]%6!2\]1!-2t&B0!x>-B0!sP%!x>0!#6[F!3_7%6!3_786!3_7E6Lf1O2SB1!#6^?!yl29!yl$!sZ3!yc0J!yc&K!yc~!yc\I!yc2I!yc2I!yc2I!ycVI!yc+I!yc+I!yc/I!yc02!yc@K!xV&J!xV18!yc'2!yc/2!sP%!yc1!wb/K!wb&L!wb~!wb\J!wb2J!wb2J!wb2J!wbVJ!wb+J!wb+J!wb/J!wb03!wb@!2f?%6!2f?1!-=9&B3!wb/3!sP%!wb-!~EG!3dH%6!3dH86!3dHE6!3dHD!y5+M!y5&N!y5~!y5\L!y52L!y52L!y52L!y5VL!y5+L!y5+L!y5/L!#B&/!y2>O!x#&N!x#1<!y2&!w-%O!w-~!w-\M!w-2M!w-2M!w-2M!w-VM!w-+M!w-+M!w-/M!}=04!|W/4!vu%!|W0!wJ9!2o0%6!2nq$SB!wM,=Q2j!$%%$B6!sH,O4SB7!-`}'!s{/!sa3!x0+P!x0~!x0\N!x02N!x02N!x02N!x0VN!x0+N!x0+N!x0/N!x008QAa!x0+8!w9%6rQAbO1!x5D!1PY%6!1PY1>Q!x&%!1PY&!#57$ef0O1QB7QApQ!#k|'gQB6!#kt&f!#kt2g!#kt'B6!#kt/!#6G&]!sM$fQ2cg04XoSB9!s7%O2dO3SB:QB6O3Q9nQ1=QB6!sY$!u?9S!u?&R!zN&;!uB+@f0!s?,O4i3u1bpB013uf1Q2gf0O6!s{;!3pb%6!3pb1?!#8p%!3pb&g04YR!#9eC!2vc%6!2vc86!2vcE6!2vc?SB<f@Q=1!|k1!u~-!t7&R!t7/!#ER&@!-]w$B=Q2pO3SB>!tO1hfB!#La,U!tU5SB?O2f0Q=1QB>QB?!wy&!sV%S!6@S$1=!su%f0!t3$!wJ%p+05;QB=f8Q2iQ5m!#m+$Q2iQ8B!tR$!6D:&3TO!6N?$!s?32y!s?:1M!s?13e!s/'jQ6rQ2r!}I/SB@!#_D$O6!uq%f:f1g04Ylf1QB@Q2uQ75f0O5O2i3v2Hr!u5$v!wA$0!%Df$!#?Z%B<O2ei3w3Hms!{S$!$`G$@i3x4__r!$_A$x!se$wi3y4Hin!sm$3y!0?Y$n211100001012!#vs%!sF$@i3z3Hf!tH%z!sSE{2H!%z^${!sRC!yW%!sL'0!sL-122000i3|1!%z$$|i3}5Hacc!uQ%}i3~4Hac!uK%~i404HsokpB2140i413Hfb!s3$1i423Hv!s3%2i435Hpin!sk$43i444Hsc0!s4$4i453Hs!sx$4!/-#$A!tn$a!u<A2a!sR$B!ubBB!s+$E!sLBE!s+$F!sLBF!s+$n!vV7!sL-n!s+$G!sLBG!u:$`!sLA2`!sR$H!srBH!s+$K!sLBK!s+$L!sLBL!s+$o!sLBo!s+$M!sLBM!u:$_!uZB!+h/$N!srBN!s+$P!sLBP!s+$Q!sLBQ!s+$R!sLB!7$,$^!y&A2!+jC$S!sL?213Si463AMS!{K$6i473AMW!s3$7i483AMP!s3$8i493AMH!s3$9i4:3AMZ!s3$:i4;2A!sL%;i4<3AP!|M%<i4=3AP1!s3$=!s+-<!sR'>3C96!s3$>i4?4C18!s`%?i4@4C1!2Xq$4@i4A4C104!s4$Ai4B5C595!sC%Bi4C2_!y}$4C!s+$:!v[+0!v[8S!sL$9!sLH8!wOB!sL%7!sLH6!sL?2!sL'Ci4D3SSZ!s3$D!t#Ci4E3SS!ut%E!sSEF3SS!zF$4F!sSEG3SSW!sS$G!sSEH3SS!u7%H!sSEI2TB!sR$I!sREJ3RT!xF%J!sS=i4K2S!zY%Ki4L4Hfl2!sZ$Li4M4SL2!su$4!~s+1!xb84Li4N4SL19!s4$N!|mA4Li4O4SL18!s4$O!uAA4Li4P4SL17!s4$P!sTEQ4SL16!s4$Q!tXER4SL15!s4$R!sTES4SL!+uv$4S!tXET4SL!+v[$4T!t&EU4SL!-@H$4U!t&EV4SL!-A,$4V!sTEW4SL!-Aj$4W!sTEX3SL!x9%X!u,EY3SL!x8%Y!sS=i4Z4Hfl!t~%Zi4[3SL!x?%[!t]+!yq9Zi4\3SL!x>%\!u2BZi4]3SL!x=%]!sSE^3SL!x<%!#8aA4Zi4_3SL!x;%_!t$E`3SL!x:%`!sSEa3SL!v9%a!tUEb3SL!s3%b!sSEc2SL!s2$c!x7C!sX%!wSBCi4d2M!#6a$d!uNA3Si4e2M!#6`$e!sREf2M!#6_$f!sREg2M!#6^$g!sREh2M!#6]$h!sREi2MF!sR$i!sREj3Hfl!sS$j!sSEk3Hfs!sS$k!sSEl2Hz!sR$l!wz?!#?g$m2P!yO%mi4n3P2!|b%ni4o3P2!|B%o!xBA3Si4p3P2!|B%p!y=A3Si4q3P2!|B%q!uBEr3P2!|B%r!t$Es3P!#98%s!sSEt2P!sR%t!tTEu2P!#4P$u!sREv2P!}n%v!sRC!vv?!wd%w5UWIN!#CM$wi4x4UIN!{K%xi4y4UPV!t9%yi4z4UHD!s4%zi4{4UST!u%%{i4|4UST!xU%|i4}3US!s3%}i4~3US!sN%~!$Fz+!tg$7i505ub_S8i51!s/$1i528ub_strm1i53!s2'8i546ub_hd2i556ub_pv2i566ub_inpn30!uX,71150151152153154155156i572UBpB2157i583AM!s3%8i593Kh!{a$59i5:3Kw!s3%!#EBCi5;3Kwr!sS$;!sSE<3Kin!sS$<!sSE=3Kh!}r$5=!sSE>3Kp!sS%>!sSE?3Kw!sS%?!yU?!y5$5@5Vwr!3$]$5@i5A3Vti!s3$Ai5B6Vinlen!s6$Bi5C3Va!sC%Ci5D3Vn!s3%Di5E3Vhw!s3$Ei5F3Vih!s3$Fi5G3V!#Wd$5Gi5H3Vsl!s3$Hi5I5Vlo!#U9$5Ii5J4V!#Tv%5Ji5K7Vhshift!s7$Ki5L6Vhmas!sU%Li5M3Vh!sq%Mi5N3Vh!sa%Ni5O6Vw!sP+Oi5P3Vp!sP%Pi5Q4Vwsz!s4$Qi5R3Vw!sA%Ri5S3Vw!sk%!3ZwCfDQ2dfC!#_f4!s:&!#_c<f!$7~5SBA!#rJ-e!tLG!#cu$bQ2cQ!#cp%bO2dO3Q1=e!tg5B:!s>-!#`?1!7T`/!ss$5Q1W!ss$O!/?L%!tn2i5T4Lil!yY$5Ti5U4Lai!s4%Ui5V4Ln!s4&Vi5W3L!w`&Wi5X3L!w$&Xi5Y3LIN!s3$Yi5Z5Lstrm!s5$Zi5[3LHD!s3$[i5\3LPV!s3$\i5]2LW!s2$]i5^2LS!s2$^i5_3Ls!{'%_i5`3Hge!{g$`i5a2HL!s2$ai5b2HK!s2$bi5c2HW!s2$ci5d3HRI!s3$d!|S$p!ub$Xi5e4reg!#33$eo").
Qed.

Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac hw_regs :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; repeat split; first [reg_goal HR Hfr | fr_weak Hfr]
  end.

Lemma hw_call1A_h : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s ->
  let curr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s in
  let init := if 258 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - curr then 258 else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window_size s - curr in
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memset) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x9ac)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + -288)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + curr) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw init /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw curr
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5952)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2.
  intros regs m s HRI HW HK HL Hlt Hc curr init. subst init curr. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
           else ds_window_size s - (ds_strstart s + ds_lookahead s))
    with (if ds_window_size s - (ds_strstart s + ds_lookahead s) <? 258
          then ds_window_size s - (ds_strstart s + ds_lookahead s) else 258)
    by (destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))),
                 (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258); lia).
  destruct (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
  - run_hw s [false; false; false; false; false; false; false; false; false; false; true] HWR2.
    6: fo_acc_pre.
    21: try symexF_acc.
    20: try symexF_acc.
    19: try symexF_acc.
    18: try symexF_acc.
    17: try symexF_acc.
    16: try symexF_acc.
    15: try symexF_acc.
    14: try symexF_acc.
    13: try symexF_acc.
    12: try symexF_acc.
    11: try symexF_acc.
    10: try symexF_acc.
    9: try symexF_acc.
    8: try symexF_acc.
    7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    12: fo_sok_one.
    11: fo_sok_one.
    10: fo_sok_one.
    9: fo_sok_one.
    8: fo_sok_one.
    7: fo_sok_one.
    6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    27: symex_cbn; symex_auto.
    26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; false; false; false; false; false; false] HWR2.
    6: fo_acc_pre.
    21: try symexF_acc.
    20: try symexF_acc.
    19: try symexF_acc.
    18: try symexF_acc.
    17: try symexF_acc.
    16: try symexF_acc.
    15: try symexF_acc.
    14: try symexF_acc.
    13: try symexF_acc.
    12: try symexF_acc.
    11: try symexF_acc.
    10: try symexF_acc.
    9: try symexF_acc.
    8: try symexF_acc.
    7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    12: fo_sok_one.
    11: fo_sok_one.
    10: fo_sok_one.
    9: fo_sok_one.
    8: fo_sok_one.
    7: fo_sok_one.
    6: fo_sok_one.
    5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    27: symex_cbn; symex_auto.
    26: symex_cbn; symex_auto.
    25: symex_cbn; symex_auto.
    24: symex_cbn; symex_auto.
    23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto.
    21: symex_cbn; symex_auto.
    20: symex_cbn; symex_auto.
    19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto.
    17: symex_cbn; symex_auto.
    16: symex_cbn; symex_auto.
    15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto.
    13: symex_cbn; symex_auto.
    12: symex_cbn; symex_auto.
    11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto.
    9: symex_cbn; symex_auto.
    8: symex_cbn; symex_auto.
    7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto.
    5: symex_cbn; symex_auto.
    4: symex_cbn; symex_auto.
    3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto.
    1: symex_cbn; symex_auto.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [hw_close | ubs_close] end.
    fwa_unhide. hw_regs.
Qed.

End Walk.
End FXG.
