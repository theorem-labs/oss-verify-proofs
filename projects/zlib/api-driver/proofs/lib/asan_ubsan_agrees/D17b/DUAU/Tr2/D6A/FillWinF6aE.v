(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                            's D6A/FillWinF6aE replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the insert loop (f + 0x620: ins_h,
   prev[str & w_mask] and head[ins_h] each behind its shadow check; the twin of FillWin6uC.il_exit / il_step /
   il_loop) and the loop test (f + 0x758: back to f + 0x144, or out to f + 0x8ec; the twin of
   FillWin6uC.cond_run). *)
(* BOTH twin (                 ,           's        (A)                                       ; template: the ASan
   text, F/lead/tree D6A/FillWinF6aE.v         ; the both-only shape of the walks is        's 11-02 both text
                                                                      , DATA ONLY, through my generator
                                 every stop, register, direction and read below is read by me on the current both
   code,                                                   , fill_window = f_fill_window+0x0, l.97639-     ; my map
                        ): the insert loop and the loop test of the both fill_window, over Both/D6A/FillWin6aA (r5),
   FillWinF6aK, FillWinF6aC (fwk, fw_chain) and FillWinF6aD (ILREGSA).
   - the insert loop's head is f + 0x5d8 (t1 = insert; FillWinF6aD.ILREGSA); a pass is 75 instructions (76 on the
     way out) with 21 branches: insert = 0, UBSan's no-wrap / nonzero / alignment checks on window + str + 2,
     head + 2 h and prev + 2 (str & w_mask), and the shadow checks; 14 reads;
   - the loop test is f + 0x774: lookahead > 261 goes out to f + 0x914; else strm (UBSan: nonzero, 8-aligned) and
     avail_in behind their shadow bytes: avail_in <> 0 goes back to the loop head f + 0x14c, else out to f + 0x914.
   The pass registers are FillWin6aA.LREGSP (the template has LREGSB), and no slot of FWX is read (the template
   carries FWX m through). *)

(*               no 11-15 address literal is left in comments: the listing addresses (both-patched.dis e786d02d, which sits
   0xde8 above the       Both table in deflate.c's code) are written function + offset (                      ). *)
(*     SPEED (            , proof only;                    ): keep_arith before the whole-context lia (fwa_lia override, div_lia, 1 closer(s)); the 11-15 tactics stay the fallback. Statements unchanged. *)
(* SPEED HELPER EDITION, PROOF ONLY (         ,           , for the owner             ;            's        brief),
   over             's text of this path, md5                                  (generator                 of          ):
   (1) a text-local OPEN form of E1/SymEx2F.symexF (             's ASan     (2) form: its six side assertions
       closed by their own sentences, the branch tactics word for word) in run_il / run_lt; each run's elements one
       per sentence, last first, and the closer sweep one sentence per goal (the main mstepsF goal skipped);
   (2) il_post's il_finA one step per sentence (il_pre, il_s1 .. il_s19, word for word);
   (3) il_stepA's Qed cut at its case split: two ADDED Section lemmas il_stepA_brk / il_stepA_cont (each il_stepA's
       statement with the case as a premise; the owner's          ); il_stepA from the two;
   (4) `Proof using` pins on every Section lemma (            rule (b)), each list = the variables its proof uses.
   keep_arith and the 11-15 tactics stay. Every old closed name kernel-compared (           ) with this path's
   f5402587 text built side by side. *)
(* SPLIT (         ,           ;              /                    constants-in-the-main shape): every old name stays
   a constant of this text. The heavy proofs of il_exitA, il_stepA_brk are FillWinF6aEa.<name>_h, word for word; each lemma here keeps
   its statement and pin and is proved by `exact` of its _h applied to its closed Section arguments. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aEa.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aE () := KReplay.lz_vm "#%8oC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A:FillWin6aA2RI!t#y4CSTL!t%y6LREGSP!w_25Logic2eq00C8!wW[PropExec4getrK!y3D!zH>1Z!zA/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!z`x<ds_lookahead!wT83and00C56Stdlib6ZArith6BinInt1Z2le!v_@1!u-y;cs_avail_in!t0y7ds_strm!up>t!sB<3pow!xi`!|8&Mem5fp_sp!}<n6Segs6a8s6a_segs!~?zFW_STK!u{j4fp_S!w4=add!t7_8DSLayout8dsl_SIZE!u,nW!thip_window!u{=mul!{py9ds_w_size!{9nPV!v6h6p_prev!tgnHD!tgkhead!#7\|hash!w[o7fp!#5F$!utj!srdZ!{a'z!}Kq5fp_IN!tih5zp!#9vn6ZIface7arr_lenI!#<F>0!ypy8cs_input!t,m!w@'!uX$wf_wsr!x8nwf!tx}hsr!t'y5wf_ni!x0y:cs_next!#AOo!u33ai!t&y8wf_inlen!#:h}!#<5$!#Db{prev!t+}!#9Jo!#3v%3arr!u$}wrap!#OM9x00I!~h[4LibA5ExecF7mstepsF!#PCgmkst!#H;t7s6a_rom!#W/;4bool00C!sF<andb!#D&<ltb!x0y=MIN_LOOKAHEAD!tm=neg!tm>eqb!#8A^9!#Rg$Tac6reg_in!wgn;!#4,%F6aC3fwkK!whA2!#MDx9am_bounds!#\w[!t-$3D6U!s}+uA6ub_pre!#Tm=6modulo!#['~A!y-=div!tH~SC!#W@?3!#?li3z!#38o!#_f-FWSA!t%y3FWL!uv_6MemRel6mapped!xP=sub!t5f9!s7$_ou!w/z2LFC!#^:7notK!#gbB!~qz5slot!#Z;y8fl_list1!t,~ist2!xif4cell!wJ<3nat!#ez3!sE21!z\<4lan!#c{8!#f_$!#kvy6SHW_!#kzz3SHW!t$n8RtCellsA9rt_c!s0$!t+j5AUB218Ck6aStmt<ck_tabs_shz0C;!t1h7ShadowA4!szv3shz!syj6StackA8stk!ut%!y/nDeflKitA6a4rw!#Aoo!#:F0AM!v~k!#YP$A8amem_rng!s~r:HIGHMEM_LO!#eohdsl!#^&$!#3N65proj1!t7h;!t7$calars!swm!#Rl$A!swh9dsl_prev!sunheadA!#`:g;z!v^j!sw'9zsl!#^j%!xi76eq_in!#AQ<7add_0_r!tZh<zsl!#uf+!#FVh9apart_get!swj:fw_regions!#M|<prod01!t@j8fp_!u<$C4!wL&9micromega;ZifyClasses;rew_iff_rev!x;3Peano2l!siC5mkrelI!#?p?!#NE=of_na!#yF34Znat5Nat2Z6inj_lt!$#u72eq01!tn69SatDivModCZ_div_nonneg!s,&!sWCmod!sW2!u4;>pow_pos!sNC:pow!sJ&!vG<:comparison!vN>7!sL%e!y^=list01I!uZ5:ZM!x-,!s|$!yv$!$2C=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKi!#FQ3!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#[3A1!sxA=!sx0C!xo<4find!#^y;6lengthI!#5h@0!#5hi5!#5e%!t;'5Lists7ListDef3nth!#DQyhide!#g,8or!#N#{hidden!#3L;8ltb_spec!wC<8BoolSpec!#4:=8eq!slB7reflect!u^p!#c?,K9fwf_fact!#@h\!#jn,3!#HDm!#MD%9s!s-$_of!uxn9CalleeF6a<win_shad_rngK!{C:6Forall02I!#W<^!#hY$8sidecon!}Ob!st+c_deno!#BG_!#jC+3mkE!#3u;3app!#;|A2!tUi6NoVals!#4gi3fam!v=jF0'K!xqo1K!$Li?5Instr;branch_!sX$5!tN_!$C],4e!#<P$!sto2!v:p!u`q3!stp:!w~T2!sXT!wbq;!stp<!#FP?2!#F2E8!#D,D2!#D,H!#qC`!$LW,ed!#3+h=symex_read_le!#U878!#U8$_r!#>Y;9mod_small!#L8<div_mo!#U~<=mod_pos!#xn$!sMAneg!sM25!w%$8PreOmega1Z;div_0_r_ext!sL>mod!sL+!x/5!#RW-9and_morph!sOB6eq_iff!vi9!#T'$fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#U%DappK!#Iz?!#PQ/!{RE5Psatz06!sOK!sxL4!}@>3Pol!#NEE!sp&5!sOK7!v8N1!sRN3!#4E?3!#4EE7!#3zH!#QsE3!sIE5!t_F5!smE7!smF3!#MW75False!$4kf3rdn!#{5C1!$fg:?!s<26BvBase=bytes_le_to_Z!#Iun!#Jz$Sym6sh0_rd!#kH<2!#9Ti6szwrap!#FQiA!st%32_u64_zero!#L%B1!#K3e9scs!#K4n=!tj%_of_rev!#b~73an!#fRa!t=,7pins_okI!#A@n0!#?djvv!u\i8vb_goals!$=+k;Lmatch!$GL%b_range!t+x2wb!u+yp!u+~l2pb!xsj3vf!{Rj8f!xt'!|Iirg!su$!#XNe6!#q~$00K!srm!#53f7flat_ok!#XM<snd!t6f6sok!t5@fs!#6]i8!w{&!#`hg6acc!#xo^!sq-<rng_acc_litZ!#@mD4!v+_7!v+%F7accs_ok!srg8run_acc!$;hy4fwCA!xpi;entry!$~A$!upg<symexF!#oh%!{re9sym!%$/%1!#3afs!uf$!$U1]!ti8!#e~f3ru!$e'>N00!$}h@;bv_unsigned!sPA5bv_eq!#5gfreg!|Ac!w_+_reg!#:&jchang!#ZKj7sr_pins!u\f5sr_i!#8qginv!w?i4s_pc!snf9mem!#Ipd!vF+_log!$,e9x!#Idj:!$ZN$_sub".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               #[local], the     's        zify-flag        *)
Unset Lia Cache. Unset Nia Cache.
(*           SPEED HELPER (proof only), from              's ASan     (2) edition (D17b/DUA/Tr2/D6A/FillWinF6aE         ):
   text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are left open (first
   branch idtac) and closed by their own sentences (the branch tactics word for word) *)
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
(*     speed (            , proof only;                    ): keep only the Z-arithmetic facts before a whole-context
   lia / Z.div_mod_to_equations (           's     form in the ASan r2 twins); the 11-15 tactics stay the fallback *)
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
(* both: UBSan's nonzero window and stream (the caller's TrApi6a.UBT) *)
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation ILREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA S p).
Local Abbreviation SHW_RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_ins_h := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updPV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).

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

(* a read of a window / head / prev element through its cells fact *)
Local Ltac cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?f ?i =>
      match goal with
      | Hc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P ?st ?w ?N f |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a w (f i));
          [ replace a with (P + st * i)
              by (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia);
            apply Hc; lia
          | symmetry; apply Z.mod_small; cbn -[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb]; first [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_range | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_range] ]
      end
  end.

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac sz_close :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

(* a closer for a run's side goals only, never the main goal (FillWinF6aB's) *)
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
(* both's UBSan checks (FillWinF6aB's): no wrap, nonzero, aligned; the comparisons' ifs split, then arithmetic *)
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

(** the insert loop's invariant (FillWin6uC.ILINV's) *)
Definition ILINV (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (str : Z) : Prop :=
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s < 32 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s = hs - 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s = ws - 1
  /\ 0 <= str /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - str /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s
  /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s < 2 ^ 31 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= 2 * ws
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536).

(** one pass of the insert loop (FillWin6uC.il_next's) *)
Definition il_nextA (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (str : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state :=
  let h := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)) in
  let s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s h in
  let s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) h)) in
  let s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)) in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_insert s3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1).

(** insert = 0 at the loop's head: straight to the loop test (f + 0x774) *)
Lemma il_exitA : forall regs m s str,
  LREGSP regs -> ILREGSA regs s str -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s = 0 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HFW.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aEa.il_exitA_h fx mem S sp p zp ds RNG HFW HF).
Qed.

(* the pins at the insert loop's head: LREGSP's and ILREGSA's (EVar 41 insert, 42 str, 46 lookahead, 44 hash_shift,
   45 hash_mask) *)
Definition LPI : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPP ++
  [(6, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 46); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (17, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EXor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-1)));
   (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 128)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 44); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 45);
   (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5932)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

(* one pass's reads (as on ASan): ins_h's shadow, window[str + 2]'s, ins_h, window[str + 2], head's field shadow, head,
   head[h]'s shadow, prev's field shadow, head[h], w_mask's shadow, prev, w_mask, prev[str & w_mask]'s shadow,
   insert's shadow (head[h]'s second shadow load takes no entry) *)
Definition ILR : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 43); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EApp1 0%nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2)));
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 48);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 47); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)].

Local Ltac run_il s str X dirs :=
  let pins := eval vm_compute in LPI in
  let rdv := eval vm_compute in ILR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 80%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 31);
       (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s; str; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s;
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X] NoVals
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) F0'
      RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_il m s HRI HK HL HI HIV :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  let UWIN1 := fresh "UWIN1" in pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_win1 _ _ HUBT) as UWIN1;
  pose proof HL as (((P2 & P8 & P9 & P19 & P23 & P24 & P25 & P26 & P27) & P1) & P18 & P20 & P22);
  pose proof HI as (I6 & I12 & I14 & I13 & I17 & I15 & I16 & I5 & I21);
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb);
  open_ri HRI;
  lazymatch goal with Hz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C120 := fresh "C120" in let C88 := fresh "C88" in let C112 := fresh "C112" in let C5932 := fresh "C5932" in
    let C128 := fresh "C128" in
    cellS Hz dsl_head C120; cellS Hz dsl_w_mask C88; cellS Hz dsl_prev C112; cellS Hz dsl_insert C5932;
    cellS Hz dsl_ins_h C128;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C120, C88, C112, C5932, C128;
    let Hwin := fresh "Hwin" in let Hhead := fresh "Hhead" in
    pose proof Hz as (_ & Hwin & Hprev & Hhead & _);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_windowA in Hwin; rewrite Kwl in Hwin; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_prevA in Hprev; rewrite Kpl in Hprev;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_headA in Hhead; rewrite Khl in Hhead;
    assert (Hcw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m W 1 1 (2 * ws) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin); intros i Hi; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get; [|rewrite Kwl; exact Hi];
      intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj | ];
    assert (Hch : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)));
    [ refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead); intros i Hi; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb_get; [|rewrite Khl; exact Hi];
      intros j Hj; apply Hhb; rewrite <- Khl; exact Hj | ];
    clear Hwin
  end;
  apart 1%nat 3%nat; apart 1%nat 4%nat; apart 3%nat 4%nat.

(* the pass touches no frame slot: drop the frame's facts before the walk *)
Local Ltac il_trim :=
  repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp + _)) _ = _ |- _ => clear H end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
             repeat match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden in H end;
             Z.div_mod_to_equations; lia) ].

(* a side goal of the pass, without fwa_lia's per-disjunction retries *)
Local Ltac il_close :=
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | symex_sok_auto | symex_store_auto | zcond_close | cells_rd
        | rewrite ?Z.mod_small by lia; first [cells_rd | sh_rd]
        | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(* lia with at most one of the hidden disjunctions (a separation needs one; all of them at once is 2^k cases) *)
Local Ltac hlia := first [ lia | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.hidden ?P |- _ => solve [pose proof (H : P); lia] end ].

(* a pass's end (FillWin6uC.il_fin's): the four stores (ins_h, prev[Y], head[X], insert) as il_nextA's four updates *)
Local Ltac il_finA s str X Y s1 s2 s3 :=
  lazymatch goal with
  | HRI : RI ?m s, HK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL _ s,
    Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)), Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)),
    Hhb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536,
    Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _, Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _,
    HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1)) by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia]
      | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx
      | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))), (Z.ltb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s2)
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)));
      [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia);
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hhd
      | let Hh3 := fresh "Hh3" in
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                     (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X)))
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia]
          | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx
          | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s3)
            by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_head; [exact HK2 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl]);
          replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_insert; exact HK3|];
          split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSC; repeat split; regkeep Hfr; assumption|];
          split;
          [ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr
          | split; [| fr_weak Hfr];
            unfold ILINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end.

(* the pass's hash, update_hash's value, and il_nextA's three intermediate states named *)
Local Ltac il_post s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) in *;
  set (X := Z.land (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s)) (F 0%nat (str + 2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s)) in *;
  set (Y := Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256, Kwl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)));
    [ subst X F; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam];
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s X);
      set (s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) X)));
      set (s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)));
      il_finA s str X Y s1 s2 s3 ]
  end.

(*           SPEED HELPER (proof only; the ASan     form of              's         ): il_post one step per sentence
   (il_pre, then il_finA's steps il_s1 .. il_s19 word for word; each binds the hypotheses it needs by type, as il_finA's
   lazymatch does; AU's il_finA has no FWX step, so no il_s16) *)
Local Ltac il_pre s str :=
  apart 0%nat 1%nat; apart 0%nat 3%nat; apart 0%nat 4%nat; fwa_hide;
  set (F := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) in *;
  set (X := Z.land (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_shift s)) (F 0%nat (str + 2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_mask s)) in *;
  set (Y := Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) in *;
  lazymatch goal with Hwb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) i < 256, Kwl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) = _ |- _ =>
    let EX := fresh "EX" in
    assert (EX : X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.update_hash s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_ins_h s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (str + 2)));
    [ subst X F; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam];
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia);
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.update_hash_sllw; try reflexivity; lia
    | unfold il_nextA; rewrite <- EX;
      set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_ins_h s X);
      set (s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_prev s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s1) (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s1) X)));
      set (s3 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_head s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s2) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str)))
      ]
  end.
Local Ltac il_s1 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ ?R, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|] end;
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))
    by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.Z_to_le_bytes_eqm 2 str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1)) by lia.
Local Ltac il_s2 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, HK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL _ s |- _ =>
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_ins_h ds s X HK) as HK1; fold s1 in HK1 end.
Local Ltac il_s3 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ =>
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)))
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hprev) end.
(*         il_s3 / il_s9a / il_s9b (1.7-1.8 s) in pieces: the assert, then MemRel.cells_write_other's apply with its six
   arithmetic premises one per sentence (`try (cbn; hlia)`, word for word), the cells premise by the same hypothesis *)
Local Ltac il_s3a s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ =>
    assert (Hp1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s))) end.
Local Ltac il_cwo := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes.
Local Ltac il_cwo_side := try (cbn; hlia).
Local Ltac il_s3x s :=
  lazymatch goal with HRI : RI ?m s, Hprev : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) |- _ => exact Hprev end.
Local Ltac il_s9x s :=
  lazymatch goal with HRI : RI ?m s, Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) |- _ => exact Hhd end.
Local Ltac il_s4 s str X Y s1 s2 s3 Hp1 :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ PV 2 2 ws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s)) Y (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X) Hp1
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
  replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia.
Local Ltac il_s5 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI2 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                         (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) s2) end.
Local Ltac il_s6 s str X Y s1 s2 s3 HRI1 HK1 := eapply (RI_updPV _ _ s1 _ HRI1 HK1).
Local Ltac il_s6a :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try lia; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; lia].
Local Ltac il_s6b := intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.wbytes_grows; exact Hx.
Local Ltac il_s6c s str X Y s1 s2 s3 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl end.
Local Ltac il_s6d s str X Y s1 s2 s3 Hp2 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
    subst Y; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Kpl;
    destruct (Z.eqb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))),
             (Z.leb_spec 0 (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s))), (Z.ltb_spec (Z.land str (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask s)) ws);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s7 s str X Y s1 s2 s3 HK1 :=
  lazymatch goal with Kpl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) = _ |- _ =>
    assert (HK2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s2)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_prev; [exact HK1 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s1; dsred; exact Kpl]) end.
Local Ltac il_s8 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (Hh2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                   (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X))) HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s))) end.
Local Ltac il_s9a s str X Y s1 s2 s3 :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia).
Local Ltac il_s9b s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s, Hhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells _ ?m _ 2 2 _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) |- _ =>
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_other; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; try (cbn; hlia); exact Hhd end.
Local Ltac il_s10 s str X Y s1 s2 s3 Hh2 :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells_write_cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ HD 2 2 hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s)) X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str) Hh2
                ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
  replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia.
Local Ltac il_s11 s str X Y s1 s2 s3 :=
  lazymatch goal with HRI : RI ?m s |- _ =>
    assert (HRI3 : RI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128)) (Z_to_le_bytes 4 X)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PV + Y * 2 ^ 1))
                                 (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) X)))
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16 str))) s3) end.
Local Ltac il_s12 s str X Y s1 s2 s3 HRI2 HK2 := eapply (RI_updHD _ _ s2 _ HRI2 HK2).
Local Ltac il_s12c s str X Y s1 s2 s3 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl end.
Local Ltac il_s12d s str X Y s1 s2 s3 Hh3 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ =>
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_inb; rewrite Khl;
    destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
      cbn [andb]; try reflexivity; lia end.
Local Ltac il_s13 s str X Y s1 s2 s3 HK2 :=
  lazymatch goal with Khl : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) = _ |- _ =>
    assert (HK3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds s3)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_set_head; [exact HK2 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len_set; subst s2 s1; dsred; exact Khl]) end;
  replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s + -1) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia).
Local Ltac il_s14 HRI3 HK3 := split; [apply RI_insert; [exact HRI3 | exact HK3]|].
Local Ltac il_s15 HK3 := split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL_insert; exact HK3|].
Local Ltac il_s17 :=
  lazymatch goal with Hfr : forall r : reg, _ |- _ =>
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSC; repeat split; regkeep Hfr; assumption|] end.
Local Ltac il_s18 s str X Y s1 s2 s3 :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _ |- _ =>
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aD.ILREGSA; subst s3 s2 s1; dsred; repeat split; reg_goal HR Hfr end.
Local Ltac il_s19 s str X Y s1 s2 s3 :=
  lazymatch goal with Hfr : forall r : reg, _,
    Hhb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) i < 65536, Hpb : forall i, _ -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) i < 65536 |- _ =>
    split; [| fr_weak Hfr];
    unfold ILINV; subst s3 s2 s1; dsred;
    repeat match goal with |- _ /\ _ => split end; try lia;
    first
      [ assumption
      | let i := fresh "i" in let Hi := fresh "Hi" in
        intros i Hi; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get_set;
        destruct (_ && _);
        [ first [ apply Hhb; lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap16_range str); lia ]
        | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] end.


(** one pass of the insert loop: back to its head (f + 0x5d8) while lookahead + insert stays >= 3, else to the loop
    test (f + 0x774) *)
(*           SPEED HELPER (proof only; the ASan     form): il_stepA's Qed (2.19 s) cut at its case split: one Section
   lemma per case, each il_stepA's statement verbatim with the case as a premise and il_stepA's proof with the other
   case closed; il_stepA from the two *)
Lemma il_stepA_brk : forall regs m s str, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s - 1 < 3 ->
  RI m s -> CSTL s -> LREGSP regs -> ILREGSA regs s str -> ILINV s str ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s <> 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s4 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s4 <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGSP R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  exact (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aEa.il_stepA_brk_h fx mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HUBT HLFimg).
Qed.

Lemma il_stepA_cont : forall regs m s str, 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s - 1 ->
  RI m s -> CSTL s -> LREGSP regs -> ILREGSA regs s str -> ILINV s str ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s <> 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s4 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s4 <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGSP R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s str R30P HRI HK HL HI HIV Hnz Hbig s4. open_il m s HRI HK HL HI HIV. il_trim.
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
                (ds_hash_mask s))
      [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; true].
    (*           SPEED HELPER (proof only): the run's branches one element per sentence, last first, then the closer sweep one sentence per goal, the main mstepsF goal skipped (count        19 accesses, 17 stack-region goals, 45 side conditions, 31 goals) *)
    6: fo_acc_pre.
    24: try symexF_acc.
    23: try symexF_acc.
    22: try symexF_acc.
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
    21: fo_sok_one.
    20: fo_sok_one.
    19: fo_sok_one.
    18: fo_sok_one.
    17: fo_sok_one.
    16: fo_sok_one.
    15: fo_sok_one.
    14: fo_sok_one.
    13: fo_sok_one.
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
    45: symex_cbn; symex_auto.
    44: symex_cbn; symex_auto.
    43: symex_cbn; symex_auto.
    42: symex_cbn; symex_auto.
    41: symex_cbn; symex_auto.
    40: symex_cbn; symex_auto.
    39: symex_cbn; symex_auto.
    38: symex_cbn; symex_auto.
    37: symex_cbn; symex_auto.
    36: symex_cbn; symex_auto.
    35: symex_cbn; symex_auto.
    34: symex_cbn; symex_auto.
    33: symex_cbn; symex_auto.
    32: symex_cbn; symex_auto.
    31: symex_cbn; symex_auto.
    30: symex_cbn; symex_auto.
    29: symex_cbn; symex_auto.
    28: symex_cbn; symex_auto.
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
    31: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    30: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    29: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    28: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    27: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    26: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    25: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    24: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    23: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    22: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    21: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    20: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    19: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    18: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    17: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    16: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    15: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    14: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    13: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    12: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    11: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    10: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    9: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    8: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    7: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    6: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    5: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    4: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    3: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    2: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    1: lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ _] => idtac | _ => try solve [il_close | ubs_close] end.
    il_pre s str.
    il_s1 s str X Y s1 s2 s3.
    il_s2 s str X Y s1 s2 s3.
    il_s3a s str X Y s1 s2 s3.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side. 1: il_s3x s.
    il_s4 s str X Y s1 s2 s3 Hp1.
    il_s5 s str X Y s1 s2 s3.
    il_s6 s str X Y s1 s2 s3 HRI1 HK1.
    il_s6a. il_s6b.
    il_s6c s str X Y s1 s2 s3.
    il_s6d s str X Y s1 s2 s3 Hp2.
    il_s7 s str X Y s1 s2 s3 HK1.
    il_s8 s str X Y s1 s2 s3.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side.
    il_cwo. 7: il_cwo_side. 6: il_cwo_side. 5: il_cwo_side. 4: il_cwo_side. 3: il_cwo_side. 2: il_cwo_side. 1: il_s9x s.
    il_s10 s str X Y s1 s2 s3 Hh2.
    il_s11 s str X Y s1 s2 s3.
    il_s12 s str X Y s1 s2 s3 HRI2 HK2.
    il_s6a. il_s6b.
    il_s12c s str X Y s1 s2 s3.
    il_s12d s str X Y s1 s2 s3 Hh3.
    il_s13 s str X Y s1 s2 s3 HK2.
    il_s14 HRI3 HK3. il_s15 HK3.
    il_s17.
    split.
    il_s18 s str X Y s1 s2 s3.
    il_s19 s str X Y s1 s2 s3.
Qed.

Lemma il_stepA : forall regs m s str,
  RI m s -> CSTL s -> LREGSP regs -> ILREGSA regs s str -> ILINV s str ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s <> 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s ->
  let s4 := il_nextA s str in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s4 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s4 <? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGSP R /\ ILREGSA R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  intros regs m s str.
  assert (R30D : ds_lookahead s + ds_insert s - 1 < 3 \/ 3 <= ds_lookahead s + ds_insert s - 1) by lia.
  destruct R30D as [R30P | R30P].
  - exact (il_stepA_brk regs m s str R30P).
  - exact (il_stepA_cont regs m s str R30P).
Qed.

(** the whole insert loop: fill_window_insert, from its head to the loop test *)
Lemma il_loopA : forall n regs m s str,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s = Z.of_nat n ->
  RI m s -> CSTL s -> LREGSP regs -> ILREGSA regs s str -> ILINV s str ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s <> 0 -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x5d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s)) s str)
    /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert (Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_insert s)) s str)
    /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB HUBT PV2 ROM_local.
  induction n as [|n IH]; intros regs m s str Hn HRI HK HL HIL HIV Hbig.
  - destruct (il_exitA regs m s str HL HIL ltac:(lia)) as (R & Hms & HL' & A12 & Hfr).
    exists R, m. rewrite Hn. change (Z.to_nat (Z.of_nat 0)) with 0%nat. cbn [fill_window_insert].
    split; [exact Hms|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HL'|].
    split; [exact A12 | exact Hfr].
  - assert (Hnz : ds_insert s <> 0) by lia. specialize (Hbig Hnz).
    destruct (il_stepA regs m s str HRI HK HL HIL HIV Hnz Hbig)
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & HIL1 & HIV1 & Hfr1).
    rewrite (fill_window_insert_step (ds_insert s) s str) by lia.
    replace (ds_insert s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    change (str + (MIN_MATCH - 1)) with (str + 2). cbv zeta.
    lazymatch goal with |- context [fill_window_insert _ ?s4v (str + 1)] => change s4v with (il_nextA s str) end.
    lazymatch goal with |- context [if ?c <? MIN_MATCH then ?s4v else _] =>
      change s4v with (il_nextA s str); change c with (ds_lookahead (il_nextA s str) + ds_insert (il_nextA s str)) end.
    set (s4 := il_nextA s str) in *. unfold MIN_MATCH.
    assert (EL4 : ds_lookahead s4 = ds_lookahead s) by (subst s4; unfold il_nextA; dsred; reflexivity).
    destruct (Z.ltb_spec (ds_lookahead s4 + ds_insert s4) 3) as [Brk|Cont].
    + exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|].
      split; [exact HL1|]. split; [rewrite <- EL4; exact (proj1 (proj2 HIL1)) | exact Hfr1].
    + assert (Hn' : ds_insert s4 = Z.of_nat n) by (subst s4; unfold il_nextA; dsred; lia).
      destruct (IH R1 m1 s4 (str + 1) Hn' HRI1 HK1 HL1 HIL1 HIV1 ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B12 & Hfr2).
      replace (Z.to_nat (ds_insert s - 1)) with (Z.to_nat (ds_insert s4)) by (rewrite Hn'; lia).
      exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
      split; [rewrite B12, EL4; reflexivity | FillWinF6aC.fw_chain].
Qed.

(* the loop test's pins: LREGSP's, a2 = lookahead (EVar 41) *)
Definition LPT : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LPP ++ [(12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41)].

(* the loop test's reads (both): the strm field's shadow slot / shadow, &strm's slot, strm, avail_in's shadow,
   avail_in *)
Definition LTR : list (option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0);
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 42)].

Local Ltac run_lt s dirs :=
  let pins := eval vm_compute in LPT in
  let rdv := eval vm_compute in LTR in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 24%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 32)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)] NoVals
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fam (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s))) F0'
      RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms; lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac lt_fin HL :=
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSC; repeat split; reg_goal HR Hfr
           | fr_weak Hfr]
  end.

(** the loop test (f + 0x774, both): on to the next pass while lookahead < MIN_LOOKAHEAD and avail_in <> 0, else out
    to the high-water part (f + 0x914) *)
Lemma condA : forall regs m s,
  RI m s -> CSTL s -> LREGSP regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= 65536 ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD) && negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) =? 0)
                       then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LREGSP R /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAM HD2 HF HFW HLFimg HSHW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aE ()) [] "#>Kkp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp'2p'3p'4p'5g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005TS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006mS1C!sL$f1O2g008HS1D!so+f4O3g009eS1E!te%:?S1Ff5g00;FS1GQ!uo$;iS1H!u`'1!uc+IO1S1JO1S1Kg00<GS1Lg00<cS1MQ15Q1KO2dO3!tE$=FS1Ng00>PS1Of!sf$!tH$@3S1Pg00@NS1Qg00@jS1Rg00AHS1Sg00BjS1Tf4!t>%U!sq$DHS1VQ1Ug00DdS1WQ!ti&!tc&X!s6$!w?$YO2S1ZO2O2Q1PQ1QQ1RQ1Of5O1O2!s5$!s2$Q!uQ,!s%;!x0$[O1S1\O1S1]!u5$1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO2!tz$EAg00FNS1d!t4:1!s/-!s%5!vz$e!t<%!s$'S1f!s71!s;%g!u==1Q1fO1S1h!s\5i!te=!sT6jg00GiS1k!zMB3HFWO<!w:'k!sJ$!w8$!s0$Q1WQ!wl&!ue2!x0&lO1S1mO1S1nO1S1oO1S1pO2S1qO2S1r!vw$IFQ1dQ1gQ1iQ1jQ!taRRp,1SO2S1sQ!z4$JRS1tp,!z0$JoS1uO2Q1q!x2&L=!t9\VQ!{3$MIS1vp,1p!z7+tQ!s7'g00NWS1wQ1Xg00O4S1x!sn$O1O2S1yO2S1z!tZ$S1{!t]$PT!up`g00QaS1|!t]'S1}!t`'!s:&Q!tD%~!ux,Rm!tAcT:S20!tA+21!tA&!s:'Q!uv'UFS22!uv,23O2S24!tX,Vi!tXcX8S25!tX,6!tX'5!wU+YDS27!xo/ZR!tCc[_S28!sI$!tD%9!y1$tQ!s;+g00\jS2:g00^BS2;g00^`S2<Q1T!v+'1S2=O2S2>O2S2?!tl,`?Q!yI+Q!v[+!s,$g00a\!u2WS2@O4!u7'HQ1]O1S2AQ!zY/2B!sC$!tH+1HQ1aO1S2CO2S2D!ti$bi!ti<Q!t023!sH/O2S2EQ1Q!s8,Q1cO2S2F!s}$dF!s}C!w=&eb!v^1G!se$gC!tdIRQ1S!sf1HO2Q1VQ2HQ1ZO2S2I!sv$h_!t]FtQ2GQ!sg$2>O2f@Q!#=+&B!#:;%EQ2;Q2:Q!xj$j>S2JfC!#35$yO3!sH5k^S2K!sH'!w]+!sO6m<S2L!sO&!w#,!sO&g00nZS2MQ!z$$!sL$1Q2=!sn-g00onS2NfCO1Q2N!t761x!sB$!tS0!tP%2!s[%!tC,O2!s$'g011LS2OQ1>!s%$Pg011fS2PQ1dp,3RNGg0134S2Qp,2fxfGQ1GQ1<Q!#?l/1!s/'!#<,4!#<H17O1S2RO1S2SO1S2TO1S2U!xB%V!#;,2!s$'S2WQ1LO3S2XfFg014;S2YO5Q!ta'0g015US2ZQ1=g0165S2[g016SS2\Q1OfEO1g0170S2]!uf$8TS2^g0192S2_!yq%fE!w7$1RO2!x7%!uZ5!#='1!s8'!u,?`!u,&a!vR=2!vC4!s2$!v2%!t$=b!t$&cn010!s#$20000fFQ2YO5!|H&!#E3,0O3S2dQ16Q15O1S2e!y0$Zg019OS2f!va$:\S2g!v?$<7S2hO3S2iQ1EQ1=Q1Ff2f!~k$jQ1FfIf1O2O3!#GD$i201rpB1120O2O2i211RpB0121O2f0!{j/Q2J!w-$!|X8Q2KfF!|SBQ2L!sJ&!|N4Q!|I+FO!|I4Q2NfF!|D>F!|D;F!|D;!u36G!u3FG!u3CG!u39G!u3>G!u3;G!u39Q!~J-Q!~E-!|]+KQ2XfJQ!|q1Q!|l$Q2[Q!|b%IO1Q2]O2Q2^Q!|S+IO!|S02aQ!z_4J!z_-2dQ2eQ!y{+!yr%M!yr/!ym,!yh;K!tC$!w>CJ!w>CJ!w>9J!w>>J!w>;J!w>:!te5K!teCK!te9K!te>K!te;K!te7!x{DOQ2XfN!x{BM!x{7M!x{EN!x{CQ!x{QL!tC$!vp@N!vp9N!vp>N!vp;N!vp8!t?2O!t?9O!t?>O!t?;O!t?5!x/DSQ2XfR!x/BQ!x/7Q!x/ER!x/CU!x/H!vJ'Q!vJ9R!vJ>R!vJ;R!vJ6!s{/S!s{>S!s{;S!s{3!wEDWQ2XfV!wEBU!wE7U!wEEV!wECY!|NKN!tR%!v-:V!v-;V!v-4!s]/W!s];W!s]1!vcD[Q2XfZ!vcBY!vc7Y!vcEZ!vcC]!vcJ1x!tR$!uh8Z!uh1g01<W!#OfEp,3HD2p,3PV2p,3HAMO:!w%$s!s+$QQ!#Xz$!#\%3!#H^44O1S2kO1S2lO1S2m!#Du$nO!#E+/oO2S2!#[\0!sU%qO1S2rO2S2sO2S2t!tL'R!#Y3'O2S2u!s='zQ!sN%v!s7$}!s='~!s=&w!w1$1!s=&24!s=&x!s=$6!uP+!#U`'!uU4!tb$yO1S2z!u/%{O1S2|O2S2}!ss&~!t+'?!s7%30!s~,1t!#bGE!s%YbO1!s$AS3!sA>2O1!thU1!s%@o!t<;!s$;S3!#a2$34O2!yn7!#O<-8O1S35O1S36!sm57O2!#bM%S38!#bP'!wS%9O2S3:O2S3;O2O2S3<!s,%=!s,%>!s,%?!|u$,3HUBg01>7S3@!|<%!|7&O3Q!s82!#3PCaQ2Xf`!#3PA_!#3P6_O!#3PC`!#3PBc!#3PHg01?MS3A!~9+!w-$BO2S3CQ1RO3!#cU$!#dh$!s2%!|:+O2!#3{%3A!|N,!sb%D!sb&!sE+!#a%'XO2S3E!sE2!#bc+!sE$F!sE%29fh!#Ph/mO3!#V3$?mS3G!s>,n!#9:'!#PN$nQ1GQ15Q1HQ2SO1S3H!#Qy$3IO2Q1Ng01AJS3J!#5$7mO1S3KO1S3LO1S3MO1S3NO2S3O!#i80!zx&PO2S3QO2S3RO1S3S!tX=!t-&4O1S3TO1S3UO1S3V!th&W!th$Q!tc,2|O2S3XQ!t'%YO1S3Z!vQ%!t$72kO1S3[O1S3\!sx&]!sx3!#Y<:2!ui$^!|b3_O2S3`!tN&aO1S3b!#D5IpQ2Xfo!{_Bn!{_7n!{_Eo!{_Cr!{_D!yQ/p!yi'AgS3c!s>,q!w2/q!w2-3O1!w#&d!w#%!v|9!xQ%!#q{'S3fO2S3gO1S3h!y:2rQ!zV$!yR4rQ!y+$!xe1rQ!xG$!wRLtQ2Xfs!wRBr!wR7r!wREs!wRCv!wRA!s>%f0Q!w@/s!u}2t!wC'X!w>&i!w>,2spg01CDS3j!}y,2T!w8%!{y$lO1S3mO2S3nO1S3o!t':3B!t'&p!|D&PO1S3q!tY;HQ2!~M$r!s\&s!xy<3[!xq,tO2S3uO1S3v!t#=11!t&&wO1S3x!t/&y!te&`O1S3z!te>!uf${!s\&|!s\&4O1S3}!tB>2!#yk$3~O1S40!sd%41!sd&OO1S42!sd>eO1S43!s\&4!v%4[O1S45O2O1S46!tSA1Q1IO1S47O1S48O1S49!s}&:!t[&XO1S4;!{x/!vZ1!sa%<O1S4=!sa&>!wc9!w`%S4?O1S4@!tm%A!#_^-!|n$!t5+uQ!~O$!}t4v!}t:v!}t7v!}tRxQ2Xfw!}tBv!}t7v!}tEw!}tCz!}tG!}z+!u[/iO2Q!|z4wQ!|l$!|d4wQ!|N$!{{4wQ!{]$!{U4wQ!{?$!{74wQ!zq$!zi4wQ!zS$!z:4wQ!yl$!yd1wQ!yF$!xx7!sa-x!uA:x!uA:x!uA:x!uA:x!uA:x!uA:x!uA7x!uA9!sG,y!{9:z!{9:z!{97z!{9R|Q2Xf{!{9Bz!{97z!{9E{!{9C~!{9Yz!x^:{!x^:{!x^:{!x^:{!x^:{!x^:{!x^7{!x^;!s_-|!u#:|!u#:|!u#:|!u#:|!u#:|!u#7|!u#7!sE,}!z]:~!z]:~!z]7~!z]Qp+01AQ2Xp+01@!zcB~!zc7~!zcD!t%,!zf=p+01C!ziY~!xP9!tD%!xS8!sA&!xV7!sA%!xY8!sA&!x\7!sA&!x_4!s>&!xb7!sc1A!tw=A!tw=A!tw=A!tw=A!tw:A!tw5!sF0B!z\9!x$$!z_9!sA&!zb4!s>&!zeSE!ze&D!zeA!t+$!zh6!s>&!zkFD!zkFG!zkX!up&!xZ;D!xZ=D!xZ=D!xZ=D!xZ:D!xZ7!sa1E!tZ=E!tZ=E!tZ=E!tZ:E!tZ3!sD0F!z4=G!z4=G!z4:G!z4UI!z4&H!z4EG!z4:G!z4HH!z4FK!z4\G!x==H!x==H!x==H!x=:H!x=5!s_1I!t==I!t==I!t=:I!t=1!sB0J!yR=K!yR=K!yR:K!yRUM!yR&L!yREK!yR:K!yRHL!yRFO!yR\K!wx=L!wx=L!wx:L!wx3!s]1M!sx=M!sx:M!sx/!s@0N!xp=O!xp=O!xp:O!xpUQ!xp&P!xpEO!xp:O!xpHP!xpFS!xp\O!w[=P!w[:P!w[1!s[1Q!s[:Q!s[,!s>0R!x6=S!x6=S!x6:S!x6UU!x6&T!x6ES!x6:S!x6HT!x6FW!x6\S!w>:T!w>:U!w>=V!w>=V!w>:V!w>2!s]2W!sx=W!sx:W!sx/!x6GY!x6&X!x6EW!x6:W!x6HX!x6F[!#t`F!ub+Y!v==Z!v=:Z!v=0!s[2[!s[:[!s[,!vpG]!vp&\!vpE[!vp:[!vpH\!vpF_!vpP]!ux:^!ux,!tG%!$h#T!sm$!t2$O;!#p}$CbS4B!$Vc-!t~$!#|O/!s[$O9!sV%DmS4C!t;&!t,/+01_!u{$g01FHS4!#x|+!tZ%!sF/GbS4E!s8$g01HlS4F!#~f$1kO2S4GQ1k!yb%!sK&!#gU$u!s:0!$,Z'!$J5'!s?+|!s?:!#{A'23!s?2!#{y&27!s?$g01IIS4Hg01JV!vz3dsO4S4I!w?&!uL$!{^%=g01KoS4J!wz$A!sG%f0O1g01LHS4KQ1@O1S4LO3O1S4MQ!sP++01af1O1Q!sB%!y<%i221x!yA$2!x%,_O1O2!s$5!{vGb!{v&a!{vE`!{v:`!{vHa!{vFd!{vD!zR5a!zR4`!zR$Q!zM;b!tR%!zH7!sA'!xo$bQ!z14b!z16b!z1;b!z1;b!z1;b!z14Q4HQ!yk/b!yk'Q!y?2d!y?4!y:3b!y::!vH>c!vH=c!vH/c!vH5c!vH6c!vH;c!vH;c!vH;c!vHDc!vH;e!vHDc!vH7!|ZGf!|Z&e!|ZEd!|Z:d!|ZHe!|ZFh!|ZE!xe:e!xe=f!xe/f!xe5f!xe6f!xe;f!xe;f!xe;f!xeDf!xe;h!xeDf!xe8!v#:g!v#/g!v#5g!v#6g!v#;g!v#;g!v#;g!v#Dg!v#;i!v#Dg!v#5!{dGj!{d&i!{dEh!{d:h!{dHi!{dFl!{dE!xD6i!xD/j!xD5j!xD6j!xD;j!xD;j!xD;j!xDDj!xD;l!xDDj!xD6!tH+k!ub5k!ub6k!ub;k!ub;k!ub;k!ubDk!ub;m!ubDk!ub3!z~Gn!z~&m!z~El!z~:l!z~Hm!z~E20!z~E!ve$m!x#5n!x#6n!x#;n!x#;n!x#;n!x#Dn!x#:!uK$!x#An!x#4!tF+o!uM6o!uM;o!uM;o!uM;o!uMDo!uM;1!uMDo!uM1!zLF22!zL%21!zLD20!zL920!zLG!t/&!zLA4!zLI21!wj522!wj:22!wj:22!wj:22!wjC22!wj;4!wjC22!wj2!tD+3!u7;3!u7;3!u7;3!u7D3!u7;5!u7D3!u7/!yyG6!yy&5!yyE4!yy:4!yyH5!yyF8!yyJ5!wT;6!wT;6!wT;6!wTD6!wT;8!wTD6!wT0!tB+7!tt;7!tt;7!ttD7!tt;9!ttD7!tt,!yHG:!yH&9!yHE8!yH:8!yHH9!yHF<!yHJ9!w9;:!w9;:!w9D:!w9;<!w9D:!w9-!t@+;!tY;;!tYD;!tY;=!tYD;!tY'!xjG>!xj&=!xjE<!xj:<!xjH=!xjF@!xjJ=!vv;>!vvD>!vv;@!vvD>!vv+!t>+?!t>D?!t>;A!t>D?!t>%!x4GB!x4&A!x4E@!x4:@!x4HA!x4FD!x4JA!v[DB!v[;D!v[DB!v[&1Pg01LjS4N!#Oz$+02Cg01NFS4Op,1SO1O3Q!sC2Oe!#PR%dsO2S4P!#nAG2F!wJ&E!wJED!wJ:D!wJHE!wJFH!wJBI!uj/EQ!v&9FQ!ur$!va$QDS4QQ1dp+02GQ3ng01RLS4RQ!s%7g01RkS4SO1O1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZQ1tg01SJS4[!$UC4!%=N$4\O1S4]O2S4^!sC$lO1S4_O2Q3PO2S4`O5!yT$!to,!$\T%Q!$\O-11Q35O!$Zs$4a!s/$2S4bQ!tQ$Q4[Q3uQ!s{-c!s{H!$o=$S4d!sv'e!sv-g!sv/f!tsK19!ts'g!s{'h!s{%!v;'!u4$2S4i!sy@\!sK%j!sb13k!s=%k!t]I!$xM+2S4l!sq1!u'02Q!$xy0O2S4m!t2B3M!sP'n!uW2g!s=%o!vRK2yO1S4p!tK/q!t{4!$[z$r!sE%s!t%B2{!so't!ul:3w!wn'u!sO%vO5g01ShS4wO2!s$1!#3GFJ!#3G%I!#3GDH!#3G9HO!#3GFI!#3GEL!#3GA1!vX,IQ3!x,$!}=4JQ!|l%!|Y4JQ!|5%!{z4JQ!{Q%!{@4JQ!{-%!zu4JQ!zT%!z&4JQ!yk%!yZ4JQ!y1%!xp4JQ!xY%4vO5Q!x16!sR/K!uQ;K!uQ;K!uQ;K!uQ;K!uQ;K!uQ;K!uQ;K!uQ?!zZGN!zZ&M!zZEL!zZ:L!zZHM!zZFP!#?GD!uo'M!wn;N!wn;N!wn;N!wn;N!wn;N!wn;N!wn;N!wn@!sP/O!u6;O!u6;O!u6;O!u6;O!u6;O!u6;O!u6=!y|GR!y|&Q!y|EP!y|:P!y|HQ!y|FT!y|MQ!wS;R!wS;R!wS;R!wS;R!wS;R!wS;R!wS>!sN/S!ts;S!ts;S!ts;S!ts;S!ts;S!ts;!yFGV!yF&U!yFET!yF:T!yFHU!yFFX!yFMU!w8;V!w8;V!w8;V!w8;V!w8;V!w8<!sL/W!tX;W!tX;W!tX;W!tX;W!tX9!xhGZ!xh&Y!xhEX!xh:X!xhHY!xhF\!xhMY!vu;Z!vu;Z!vu;Z!vu;Z!vu:!sJ/[!t=;[!t=;[!t=;[!t=7!x2G^!x2&]!x2E\!x2:\!x2H]!x2F`!x2M]!vZ;^!vZ;^!vZ;^!vZ8!sH/_!sz;_!sz;_!sz5!wTG!$>0%2!$>0D2!$>092!$>0G2!$>0E2d!wTMa!v?;b!v?;b!v?6!sF/c!s_;c!s_3!vvG!$8L%2!$8LD2!$8L92!$8LG2!$8LE2h!vvMe!u|;f!u|4!sD/g!sD1!v@G!$3$%2!$3$D2!$3$92!$3$G2!$3$E2l!v@Mi!ua2!u}/k!#WO74!&7`$4x!#VY&yQ!#[s$!%U#'!sU'!%C1$:O1S4!%Q6$4{!sX%|!wT2!t79!&2e,2S4}!t4&!%DB/!tS$2S4~!%Cq$50Q34O2S51!t/H3~!td$52!t2&53!v$$~!scB!%EE%2S54Q4ZQ3g!sV?!#ZH%55!u5$!%XA'!tmH!uv/56!uv,4^!ue&7!ue&8!svB4\!sl'9!uX$^!u$@uO1S5:O2S5;!tB+!w7$!tC%<!tC&=!sk?!#`/%5>!w|7!w7$2S5?!sx&@!sx&A!te@d!s[%BQ4ZQ5?!uh@[O1S5CO2S5DQ4Zp,1S!tz@MO1S5EO2S5F!t},3u!tl&G!tl&H!sj?2!{@%5I!sg-g!sg&J!sg&K!#Rm5!s$,!#3kF!$7m%2!$7mD2!$7m92!$7mG2!$7mE3!$7mBT!vI,mQ!#3'$!~W4nQ!~6%!}g4nQ!}C:nQ!}+:nQ!|rAnQ!|Q%!|;4nQ!{|:nQ!{g%!{P4nQ!{>%!zo4nQ!z]:nQ!zH;nQ!z3%!yu4nQ!yc%!yMC!sZ/o!vm;o!vm;o!vm;o!vmBo!vm;o!vm;o!vm;o!vm;o!vm;o!vm<o!vm;o!vmG!}:F3!$:[%3!$:[D3!$:[93!$:[G3!$:[E34!#>#K31!y2:32!y2:32!y2:32!y2A32!y2:32!y2:32!y2:32!y2:32!y2:32!y2;32!y2:32!y2H!sX/3!vR;3!vR;3!vRB3!vR;3!vR;3!vR;3!vR;3!vR;3!vR<3!vR;3!vRE!|\G!$=>%3!$=>D3!$=>93!$=>G3!$=>E38!|\M5!xo;6!xo;6!xoB6!xo;6!xo;6!xo;6!xo;6!xo;6!xo<6!xo;6!xoF!sV/7!v7;7!v7B7!v7;7!v7;7!v7;7!v7;7!v7;7!v7<7!v7;7!v7C!{~G!$?t%3!$?tD3!$?t93!$?tG3!$?tE3<!{~M9!xT;:!xTB:!xT;:!xT;:!xT;:!xT;:!xT;:!xT<:!xT;:!xTD!sT/;!utB;!ut;;!ut;;!ut;;!ut;;!ut;;!ut<;!ut;;!utA!{HG!$BR%3!$BRD3!$BR93!$BRG3!$BRE3@!{HM=!x9B>!x9;>!x9;>!x9;>!x9;>!x9;>!x9<>!x9;>!x9B!sR/?!uR;?!uR;?!uR;?!uR;?!uR;?!uR<?!uR;?!uR?!zcG!$E%%3!$E%D3!$E%93!$E%G3!$E%E3D!zcMA!wo;B!wo;B!wo;B!wo;B!wo;B!wo<B!wo;B!wo@!sP/C!u7;C!u7;C!u7;C!u7;C!u7<C!u7;C!u7=!y~G!$G]%3!$G]D3!$G]93!$G]G3!$G]E3H!y~ME!wT;F!wT;F!wT;F!wT;F!wT<F!wT;F!wT>!sN/G!tt;G!tt;G!tt;G!tt<G!tt;G!tt;!yHG!$A^%3!$A^D3!$A^93!$A^G3!$A^E3L!yHMI!w9;J!w9;J!w9;J!w9<J!w9;J!w9<!sL/K!tY;K!tY;K!tY<K!tY;K!tY9!xjG!$?n%3!$?nD3!$?n93!$?nG3!$?nE3!$?nL3M!vv;N!vv;N!vv<N!vv;N!vv:!sJ/O!t>;O!t><O!t>;O!t>7!x4G!$=~%3!$=~D3!$=~93!$=~G3!$=~E3!$=~L3Q!v[;R!v[<R!v[;R!v[8!sH/S!s{<S!s{;S!s{5!wVG!$<6%3!$<6D3!$<693!$<6G3!$<6E3!$<6L3U!v@<V!v@;V!v@6!sF/W!s_;W!s_3!vwG!$:E%3!$:ED3!$:E93!$:EG3!$:EE3!$:EL3Y!u|;Z!u|4!sD/[!sD1!v@G!$8S%3!$8SD3!$8S93!$8SG3!$8SE3!$8SL3]!ua1g01TD!$i/%!%SeL!&Yw%4HSHW!&Yr$p,6HLFimgp+03_!v?$!t<$O@g01U!%LC1!s}&sp!sS$O6!$f$$W;S5L!uD$O1!s8%XYS5M!s80Z<S5N!u@&`p!%'d%!v9$!s=,!$}$/!sB4|!sB=!$qR-!sB4!$l`,!wQ%;Q2;Q1Q!'/D+f1O2S5O!&Y?$!&xb$Q2?O2S5!'5z%f2O2S5Qg01[PS5R!t&&ef4f3O4!x&+!s++i234len'!x>$3i242P!s2%4!v&%\cS5S!v&,2!%VX$!sC&^:S5T!v,5!&R}%Q2>O2S5UQ!sJ%a!u;,Q2>!y^'O2!s$3!{~Gc!{~&b!{~Ea!{~:a!{~Hb!{~Fe!{~D!z0%b!yv$Q!z'%c!s3&!xk'c!y~9c!y~>c!y~>c!y~>c!y~;5OQ5PQ5QQ!yM+h!yM;!yE%!y?+Q!y:+c!y:0!xi&!%Q{2!y&+d!y&K!vV+d!vV2d!vV9d!vV>d!vV>d!vV>d!vVMi!vVTd!vV7d!vV;e!vVH!|XGg!|X&f!|XEe!|X:e!|XHf!|XFi!|XE!xs$f!xs2g!xs9g!xs>g!xs>g!xs>g!xsMl!xsTg!xs7g!xs;h!xsI!u4/h!vG9h!vG>h!vG>h!vG>h!vGMm!vGTh!vG7h!vG;i!vGF!|:Gk!|:&j!|:Ei!|::i!|:Hj!|:Fm!|:E!wQ'j!xd9k!xd>k!xd>k!xd>k!xdL40!xdTk!xd7k!xd;l!xdG!u2/l!v->l!v->l!v->l!v-M1!v-Tl!v-7l!v-;m!v-D!{jGo!{j&n!{jEm!{j:m!{jHn!{jE41!{jMn!xK>o!xK>o!xK>o!xKM4!xKTo!xK7o!xK:40!xKE!u0-40!uh=40!uh=40!uhM5!uhS40!uh640!uh;1!uhB!{3F43!{3%42!{3D41!{3941!{3G!t/&!{3A5!{3L42!x,>3!x,>3!x,M8!x,T3!x,73!x,;4!x,C!u-/4!uJ>4!uJM9!uJT4!uJ74!uJ;5!uJ@!zOG7!zO&6!zOE5!zO:5!zOH6!zOF9!zOM6!wg>7!wgM<!wgT7!wg77!wg;8!wgA!u+/8!u+M=!u+T8!u+78!u+;9!u+>!ykG;!yk&:!ykE9!yk:9!ykH:!ykF=!ykM:!wIM@!wIT;!wI7;!wI;<!wI>!#by$g01_U!#b_9O5!#^m$a0S5V!#HZ&2S5W!tH$V!tC02S5X!s='|!s=0Y!s=&!|x/2S5Z!s='!vJ-2S5[!s='!u-/!{I$1Q!%J2$bHQ1k!'81'Q39O2O2S5\O2S5]O2S5^O2S5_O2S5`!y}G@!y}&?!y}E>!y}:>!y}H?!y}FB!y}EWQ5`!vC$XQ5_!uWGD!uW&C!uWEB!uW:B!uWHC!uWFF!uWE!uN$1PQ5YQ5^!uWGH!uW&G!uWEF!uW:F!uWHG!uWFJ!uWE!uN$1PQ5ZQ5]!uWGL!uW&K!uWEJ!uW:J!uWHK!uWFN!uWE!uN$1PQ5[Q5\!uWGP!uW&O!uWEN!uW:N!uWHO!uWFR!uWE[Q5\g01cb!&?G14Q!#6I'+04Pg01e0S5ag01eKS5!sTBO8!#6m$f\S5c!#8=%Q!sD,4!sD%gmS5d!sD<i<S5e!sD<jKS5f!sD'!#6x'!#8D%!vh+PO1O6g01k\S5g!sr,2zp!sG-4!#?d&p+02`O3O9!#vD'4!'P++RO2S5hQ4Z!t;+O5g01lkQ2;Q5hQ2;!s\,Sf0!sO1i251z!w<$5f0p,1Sg01mGS5ip,1SO1O6!sb,R!t=$!sd0p!%+B$!&D124S!#;30+04R!&D1$!we5T!we/S!we$Q!w`+T!s?,!#<x$d!s?;e!s?;!wQ'T!wQ<!u]%!wL+T!wL/S!wL/!|sGW!|s&V!|sEU!|s:U!|sHV!|sF!'[gD!wV5V!wV/U!wV2W!s?'V!wV2!s?4e!s?;!wV'W!wV<V!wV1W!wV/V!wV0!ti/X!t7'W!ti2!s?4e!s?;!ti'X!ti<W!ti1X!ti/W!ti,!y?G[!y?&Z!y?EY!y?:Y!y?HZ!y?F!'^CD!w-+Z!vT'Y!w-2[!s?'Z!w-2!s?4!w-'[!w-<Z!w-1[!w-/Z!w--!tN/\!t5'[!tN2!s?4!tN'\!tN<[!tN1\!tN/[!tN'!xTG_!xT&^!xTE]!xT:]!xTH^!xTFa!xTE!vk'^!vR']!vk2_!s?'^!vk2_!vk<^!vk1_!vk/^!vk+!t3/`!t3'_!t32`!t3<_!t31`!t3/_!t3%!wvG!$+j%4!$+jD4!$+j94!$+jG4!$+jE4!$+jE!vP'b!vP'a!vP2c!vP<b!vP1c!vP/b!vP&!sp/d!sp<c!sp1d!sp/cO1O4!w@G!$#R%4!$#RD4!$#R94!$#RG4!$#RE4!$#RE!v5'f!v5<e!v51g!v5/fO1O4g01mh!sD&h!sm<gO1f1O7!#Bf+h!'j\/3BO2S5jQ4VQ!sY/!#D3%o:S5kg020K!'j6%3lO1S5lQ1tQ4]Q1HQ1^O1S5mO2O2S5np!$<08O6S5oQ4SQ4RQ4SO1g021]S5p!#Yj%1RQ1RO4S5qg022!+HU05n!$=2A!+@X%5rg023MS5sg0248S5t!t>-O!'d7&!'[V%O2S5ug024PS5vg0255S5wQ2;Q5tg025TS5xQ1Vg0264S5yQ4SQ1Rg026VS5z!u#%O2S5{!t,'!s}'Q!sD&!t3,|O<g0270S5}!%;a+~!'p+%3gO2!s1'QO2S60!s4&5JO!&vC/S61g027aS6!#kc-XO2S63Q!+IN%R!s7&!+AL%Q3FO2S65!sm16Q62!xi267Q!+GC%R!s7&8!s4'DO2S69!sh1:g028RS6;Q1X!%{d$6<!vz'!tN$=!sd'P!w;+!uS%>!si'?!s/'@Q64Q4wg029:S6A!sx%f1O3pB0000i262Ha!|B$6S6B!sS%Q6!#_c-6S6CQ62!{T$!u3%DQ1sQ!u9,CO2S6E!u91FQ!u4%1pO2S6GQ!u%+1p!y>,q!wH'S6H!s/'I!tQ'!ty$1p!ty,!ts'J!sH&!sv&qO2S6K!t~1LQ5}!t~%!v4$M!t~$!xg+<!xg3N!t{&2rO2S6O!t{,2r!t{+2s!t{,P!s/'Q!t{02r!t{5R!t{02sO2S6S!t{1T!vI'YO2S6U!vI-Y!vI,Z!tL,V!s/'W!vI1Y!tL5X!vI1ZO2S6Y!tL1ZQ5}!%Im'6[!sQ&4^O2!vP-7!vP3\Q5}Q!'i}&6]!xx'`!s\/3a!s\3^!s\$!'l'%6_!sN'X!s\0Y!s\3`Q5}Q!%IH&6a!tb'?!tp0@!s\3b!t:$O!s\&c!t+'O!t:0R!s\3d!v+$!%OZ%6e!v+'~!t:00!s\3f!~P$0!#3:/gQ21Q!#3/+EO2S6h!s]1i!tq$!%J'%6j!sQ'u!t;0G!t;3kp!'0F$wQ64f:f0f1O2i271!}{%7S6lQ64Q!xU$!s5$mf;Q5zg029^S6ng02:DS6oQ!#3R%O2S6pQ6=eS6qO1S6rQ6Vp!'+r$!t/$?!t/%!t&'s!t&$S!t&'tf@Q!s^%uQ6Pp+01V!s^&E!s^1v!s^$K!s^'wfF!s^&xQ6Hp+01Y!s^&K!s^1y!s^$0!s^'zfL!s^&{Q6?g02:eS6|g02;ES6}O1g02<1S6~Q!s3'QS70Q2;!s3%oS71!s3'=MS72g02>1S73!s;'>\S74g02?;S75Q75g02?[S76g02@;S77Q2;g02@fS78!#:?'79g02AIS7:Q!s<&!#:7'7;O4g02B0S7<O7g02BPQ!t;&Q76O2S7=g02C2S7>f0f2Q5zQ2Zg02CdS7?O2S7@Q1!+IY$2DDf0f2O2Q7?O3dg02E0!tP%f1O3S7AO4S7Bi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q5uf0i2;7__arith!s<$;i2<7__sat45!s7$<i2=!s7&4!s7$=i2>2z!sT%>i2?!sC&2!s7$?i2@!s7&1!s7$@!sN'A!s=%39!s7$Ai2B!s7&8!s7$B!sN'C!s=&7!s7$Ci2D!s7&6!s7$D!sN'E!s=%2!se%Ei2F!s7&!t/%Fi2G!s_&0!s7$Gi2H!s7&!th%Hi2I!s7&!u2%Ii2J!s7&3!s7$Ji2K!s7&!uq%Ki2L!s7&!v;%L!tb-C!u>-Ai2M!u}&!tL%M!s+$!v'%?i2N!sC&!t6%N!s+$=!s+$<i2O!sC&!ug%Oi2P!s7&!v1%Pi2Q!s7&!ur%QO4Q5sQ5t!#A`'4!#9/&!#Ah%4_O2S7CQ5vQ!#B`&Q5xQ1VQ5y!#B=4|Q4YQ4_!#BF%!sb%DO<Q5~Q61Q63Q66Q67Q6:Q6<Q6@Q6BQ6CQ6DQ6FQ6GQ6IQ6JQ6LQ6MQ6NQ6OQ6QQ6RQ6TQ6UQ6WQ6XQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6iQ6jQ!#5K-lQ6mQ!#4V1sQ6tQ!#421vQ6wQ!#3f1yQ6zQ6{Q6?Q6|Q6}O1Q!#33%Q!#3-%Q!#3%%Q72!}b,4Q!~m$Q76Q!~c$Q7;Q!~N+!v?%EO4Q7<O7Q7=Q7!xs%!wd%!zM%:Q7Cf!xy%;!xV%!xb->!y,%!y9-!s8%A!s+$B!s8-!yz%D!s8-E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$!zj<!s+$!z_0!s+$!zT0!s+$O!s+$P!s+$!z3$t!#K1,EOS7Fg02EoS7G!#K9$O2S7HQ5oO2S7IO2eO7g02FOS7Jg02G\S7KQ7HQ4SQ5oQ5qO4S7LQ!s:&!zR&!s?+MO2Q5kQ!#LN%WQ5qQ5r!{\'SQ4W!#KC/4O1S7NO2S7O!{Z:SQ1RQ5{Q4WQ7N!{P&!sX%P!{P~!{PLQ!{P6T!{P6W!{P6Z!{Pq9!{P,!v?%Q!{PDO!{P~!{P~!{P?!z#%WQ4YO2S7RQ1VQ7N!~Y&S!yz:!yq$7P!#6L%7DO<S7T!yr~!yr~!yrzQ!yr$!#69DS!yg7S7U!s/$!#6<~!#6<~!yg%7IO2S7VeO7Q7JQ!#5W+W!#5R+W!#5R+!#=v&!#5W1!s=+!#>50!}f%X!#>5L!zp&!#5X~!#5XJR!zd6U!zd6X!zd6[!#>&v!#5MDX!#5M~!#5M~!#5M>7RQ7SQ!#4f~!#4fJ!y$d!#36~!#36~!#36%!#3'+MQ7WO2g02H8S7Yg02ISS7ZQ1QQ2p!$'~+2!s7$}p,1SO2O2S7[f0!s\$ImS7\Q7[O1Q7YQ!s_%1tQ!'O]&5nO2S7]!s-&^!sw4Q7]!sv%_!#QG$\Q7_!sq/7^!tA%!t^&!sT'`f4!sT&`!sT,!+V'$!s|$3!#sh'1Q!&[M/!s%H1!s%R_O1!s$aS7a!v8/2~!u\%bfO!u\&b!u\01!u\$4!u\17a!#[{'O2Q2x!si%cfT!si&c!si/!#hP%~!si4!#hz&O2Q2w!si%dfY!si&d!tT0u!si$z!si5v!si,v!si%ef^!si&e!tT0s!xE&!si2!xa&2t!sd%ffc!sd&fO1g02KJ!#rt$53!#9h$4{O1S7g!zM$KlS7hQ1V!sH-7!#kz%7g!s;,O2!#sb'!sJ+O3!s:,4!s^'2ZQ!sv/5!sv7!,?[$!#uGD5!%d[%5!%cR$S7i!#uJ5f!#u:25!%dN+S7jO1S7k!#u@;5!%dTE5!%dT7S7l!#uC,1!uh,6!uh&g02LP!tc,7!zu%m!tf$g02M2S7nQ!+V&$!s<%3Q2_!s1&!~8$j!vj$!sJ'!so+!$Oq'!&qmF5!%_s%5!%^j$S7o!v`5^f2O1!v>;!%_JE5!%_J7S7p!v>1!u<1:!u<+S7qg02MU!u2%!#u_Ep,2HFO9S7rQ1Pg02O6S7s!up&1cQ4F!#4nK!#4;$!#4n,!&8F$!s$ES7tQ1cO2O3S7uQ1PQ!tO'g02P>S7vQ1cO1S7wQ4FQ7vQ7tO1Q7w!sW%x!sW/!#8F'37O2S7yQ37O3S7z!sJ/p,1SQ2oO3S7{!sb0!$S3/S7|!sC1!'+n-S7}!sC0!'#G/S7~!sC1!#v;&2|O3S80Q1PQ5U!sF-!$T95S8!%6z$2QWS82!u-383Q1PQ!s>'!u-284!sC1!u-085!sC0!u-186!sC1!u-17!u-&!sF,!u-88!ur05=!#<{$Q3JQ4FQ2p!#gw,89!#mB$8:Q5<O2!s@/;O3S8<!wF1!&:z$!ua'!s`%=Q!+g<$!t1-1z!so,!sL$Q8=!t'/O3S8>!t$7|!t$0?!t$6~!t$4?!t$3@!t$6!w'+!t$%A!t$524!t$4A!t$3B!s}45!s}0C!&;C$8D!t$1}!vu/E!sR&FQ8C!w71GO3S8HO2S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2S8OO2S8PO2S8!so$RO2S8SO2S8TO2S8UO2S8VO2S8WO2S8XO2S8YO2S8ZO2S8[!v:$uQ8Z!#6hF!$Yu%5!$Xl$S8\!#6h-c!s@,!#6J@!$Y-7S8]!#6J+S8^f0!te&1PQ7xQ8Y!tnG!$Y4%5!$X'$S8_!tn4!$XEE5!$XE7S8`!tn/af0!te&1PQ7zQ8X!tnG!$XK%5!$WB$S8b!tn4!$W\E5!$W\7S8c!tn/df0!te&1PQ7{Q8W!tnG!$Wb%5!$VY$S8e!tn4!$VsE5!$Vs7S8f!tn/gf0!te&1PQ7|Q8V!tnG!$Vy%5!$Up$S8h!tn4!$V2E5!$V27S8i!tn/jf0!te&1PQ7}Q8U!tnGT!tn&S!tn&k!tn4S!tnFV!tn9!#Bj,S8mf0!te&1PQ7~Q8T!tnGX!tn&W!tn&n!tn4W!tnFZ!tn9o!tn/pf0!te&1PQ80Q8S!tnG\!tn&[!tn&q!tn4[!tnF^!tn9r!tn/sf0!te&1PQ81Q8R!tnG`!tn&_!tn&t!tn4_!tnFb!tn9u!tn/vf0!te&1PQ83Q8Q!tnGd!tn&c!tn&w!tn4c!tnFf!tn9x!tn/yf0!te&1PQ84Q8P!tnGh!tn&g!tn&z!tn4g!tnFj!tn9{!tn/|f0!te&1PQ85Q8O!tnGl!tn&k!tn&}!tn4k!tnFn!tn9~!tn-90f0!te&1PQ86Q8N!tnF60!tn&!+vI$S91!tn4o!tnE62!tn89!$Eo,S93f0!te&1PQ87Q8M!tnG4!tn%63!tn&4!tn3!s@&!tnA6!tn95!tn/6f0!te&1PQ88Q8L!tnG8!tn&7!tn&7!tn47!tnF:!tn98!tn/9f0!te&1PQ8<Q8K!tnG<!tn&;!tn&:!tn4;!tnF>!tn9;!tn/<f0!te&1PQ8>Q8J!tnG!#D-%6!#D-%9=!tn4!#D-E6!#D-89>!tn/?f0!te&1PQ8@Q8I!tnG!#D-%6!#D-%9@!tn4!#D-E6!#D-89A!tn/Bf0!te&1PQ8BQ8H!tnG!#D-%6!#D-%9C!tn4!#D-E6!#D-89D!tn,f0!tb%g02S9S9Eg02SZS9Fg02ThS9GQ1dp+06Ig02V4S9H!s|$g02W>S9I!$99$W[S9JQ2;p,1SQ!s0&2sp!s1%!#OY+!s5&|!s50!#Ms'!s5&5!s51!#QY'!sc&!&jX'!sF&2!s611O!vY$!s6,!#YV%6HO1O1S9KQ6|Q2;O1O3!s$7g02X;S9L!s0$YHS9MQ2J!sx'2L!s0+K!s0+<!t-/O4g02ZSS9NO4S9OO3S9Pg02[]S9QQ2hg02\kS9Rg02]]S9!'DM$1Q12Q!&ld$O1S9TO1S9Ug02^kS9V!'ME7!s%sZO1S9WO1S9XO1S9YO1S9!s:$[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO4S9yQ9JQ!z]$`9S9zQ9VQ!sl%{Q5:Q4Zg02aGS9|g02bUS9}!sG$!t:$~!$Q3$:0Q9S!,%e$:1O2S:2O4S:3!s}%Q9zQ:0Q34!v9$SO1Q9SQ1RO1O4S:4!sJ'!x<&ccS:5!sG'!sO/6!ss,9{Q5CQ4ZQ9~O4S:7!s@-~Q1R!s@$VQ!uj$:8O4S:9!t32dUQ:8!t'/:!sG/Q:5g02eGS:;Q3PQ:8O2S:<!sU/=!t@-}Q9|!st&3B!#WS$!v0$>!ug:?!sb&!uG/:8Q3BQ4VQ!z]%!w`$:@O1S:AO4S:B!tl2Q:!$Dr$;O1S:Cg02fUQ1YQ:AO2S:DO2S:E!t@/FQ6|Q9FO1O3S:GO3S:HO3S:IO3S:JO3S:KO3S:LO3S:MO3S:NO3S:OO3S:PO3S:Q!#xg~!#xgG30!#xg433!#xg436!#xg439!#~i22;!#~l2g02gcS:RQ2;f!z|$SQ!$I}+hAS:T!#~{8!$#:=g02heS:UQ2;Q13O2S:V!$5|,gO2S:W!$#U&4KQ75O!$$2A:Vg02iHS:X!sk&9TO2S:Y!sk&O8!$$D:i2R4__x1pB012R!t^$Vf0!#p?&f1!so$!#:j,Rf0!#8A%jO1p+01dO!$F{$!$%'~!$%'~!$%'1Q1Qg02ioS:ZQ9OQ9xO2Q!s1&UO2O2eQ!#=6+!s<$yO4eS:[Q9E!}:$PQ:3Q:Pg02k9S:\!sQ+!&9P&Q5=!zq$g02lMS:]Q2;Q5=!w>$E!s2%f0O3!wT$5S:^!$?@%5=O2S:_Q3AQ5=!,Fn&wQ3BQ5x!#9E$:`O2S:aO2S:bO2S:cg02lkS:dQ5=Q:bg02mNS:e!$]j+:f!'f/%2;Q3Q!#on$:gO1S:h!s<%!$hk$t!t6$Q!#h=$!,KU%!sf%i!#@t+S:jg02moS:k!sG-lQ6>Q!#}e%RQ:iO2Q1VQ:i!sE$!yk'S:mg02nVS:n!sa-oQ1V!td&2S:p!sl$!s7$!sl%QQ:i!#tS%!sl'qg02o=S:r!sl-sQ:g!vu'<!uX$!sT'tg02ocS:u!sT-v!sT,:!%/>$!sU+wQ5<!s>%!s+$e!$gK':xQ!vM'Q3g!vL-J!vL$!sN,y!vK/zQ:k!sA,{!vE1y!vE&y!vE2|Q:n!s[,}Q!v40y!v4&y!v42~Q:r!s[+;0!v--J!v-/;1Q:u!sN,2!v$-yQ3g!sN,3Q5J!s=&!v#&!$\k%;4!v#-u!v#-G!v#&!sN'5!v#-;6!v#$!sA'7!v#0;5!v#%;5!v#1;8!v#$!s['9!v#0!s[%QQ;5!v#1;:!v#$!s[';!v#-G!v#0<!v#$!sN'=!sN,;5Q3u!sN,>Q5G!s=&!v#%!$b=&;?!v#,5?!v#-@!v#%!sN+@!v#/AQ:k!sA,B!v#1@!v#&@!v#2CQ:n!s[,D!v#1@!v#&@!v#2EQ:r!s[,F!v#-@!v#0GQ:u!sN,H!v#-@Q5?!sN,IQ5@!s=&!v#%!$g0&;J!v#,4^!v#-7!v#%!sN+K!v#/LQ:k!sA,M!v#1K!v#&K!v#2NQ:n!s[,O!v#1K!v#&K!v#2PQ:r!s[,Q!v#-7!v#0RQ:u!sN,S!v#-KQ4^!sN,TQ57!s=&!v#&!$g'%;U!v#-~!v#-0!v#&!sN'V!v#/W!v#$!sA'X!v#1V!v#&V!v#2Y!v#$!s['Z!v#1V!v#&V!v#2[!v#$!s['\!v#-0!v#0]!v#$!sN'^!v#-VQ4~!sN,_Q50!s=&!#3&%!$lT%;`!#3&,`!v#,3a!#3&%!sN'a!v#/bQ:k!sA,c!v#1a!v#&a!v#2dQ:n!s[,e!v#1a!v#&a!v#2fQ:r!s[,g!uW,3a!v#0hQ:u!sN,i!v#-aQ3`!sN,jQ3a!s=&!v#&!$nw%;k!v#-X!v#-Y!v#&!sN'l!v#/m!v#$!sA'n!v#1l!v#&l!v#2o!v#$!s['p!v#1l!v#&l!v#2q!v#$!s['r!v#-Y!v#0s!v#$!sN't!v#-lQ3X!sN,uQ3Y!s=&!v#&!$pd%;v!v#-O!v#-R!v#&!sN'w!v#/x!v#$!sA'y!v#1w!v#&w!v#2z!v#$!s['{!v#1w!v#&w!v#2|!v#$!s['}!v#-R!v#0~!v#$!sN&<!#<U,;wQ3O!sN+<1Q3R!s=&!v#%!$~e0<2!#Bq+1X!t0$S<3O1S<4!s<'!sV+!vI$1X!$&e/!sk%5O2Q3F!vO-<6Q:k!sL37Q6=Q1PQ65!u{$F!$r&%!sY'8Q:n!sY3!-Fe$!tf$2S<!,t2$!s7$3F!v^%!,gF$!sl-;Q:r!sl3<Q<3!uD&<5!vd/<=Q:u!sT3>!sT,3F!$@8+!sZ+?Q<5!sC&!vp%!$vC0<@Q!vZ+!s@,!vZ-!sU2AO2Q3E!vZ/BQ:k!sL3C!vZ'h!vZ$E!vZ2DQ:n!sY3EQ!vO0E!vO&E!vO2FQ:r!sa3G!vO-A!vO0HQ:u!sT3I!vO-E!$DL+!sZ+JQ<A!sC'!vO%!%,>/<K!#J4,B!zA&LO1S<M!ve'5!ve03B!$0#0!sk$NO2Q3D!ve/O!ve$!sL1!&D\%!s4&Q!vp$!yz$3D!s:$!v5,R!vp$!sd1S!sP$B!zL&T!~+'B!tG$!v{$D!v{2U!v{$!sl1VQ<L!v{'N!v{0W!v{$!sT1X!sT,3D!$I4+!sZ+YQ<N!sC';Q!#N+&!sa$ZQ!v`'!#Mn-B!'KE'!sK$[O2Q3C!vV/\Q!#Mi&!sG$]Q!vF&E!uc$C!vF2^Q!#M\&!sT$_Q!v60C!v6&C!v62`Q!#ML&!s\$a!v1-[!v10bQ!#MG&!sO$c!v+-C!#MG/<dQ<[!s>%Q2;f5Q5zQ6nQ!$~s$!u%%Q<QeS<eO1S<f!#7e'f0O2S<g!#W%$!sN%S<hf=Q!sO%i!sO,8O2S<jQ1Vf8!sO+kfE!$}r$<l!sO,!#Gc$f@!%$:&<mfM!sL&n!sL,!-Oq$fH!sL+ofU!u'1Q!u'$6>eS<pO1S<q!sc,!%5Y$fP!sK&S<rf]Q!sL%!-'%'RfX!sL%X!sL+tfe!sL&!-%j'Rf`!sL%`!sL+vfm!sL&w!sL,h!sL%h!sL+xfu!sL&y!sL,!%5>$fp!sL+zf}!sL&{!sL,x!sL%x!sL+|p+01F!sO&!-'>'Rp+01A!sR$!s0$!sU+~p+01N!sU%=0!sU0I!sU+I!sU'=1p+01V!sU&2!sU0Q!sU+Q!sU+3Q5!vb,Q1tp!,5n$4O2S=!s'$5Q1VQ=4Q:bO2S=6O2S=7Q1PQ!s?+!#X{-!zv$=8O2S=9O2S=:O2S=;g030IS=<Q=5Q=6!s+$:g0312S==!s4$5Q5zp-0Q=5O2O3Q5vQ!%@_%VQ2;f!%5B$2!s4%Q2;g031XQ1Vf1f0O2O1i2S1y!sJ$S!sP%S=>Q=4Q=4!#Z{%=4O2Q:bQ=9g0326S=?!t-&!s%/1W!t:/!s19!sJ$Q2;!s~%g032\S=@!td+3?S=AQ1W!tg&4O2i2T1m!sc$Ti2U1n!s1$US=B!vQ$X!%@w&XO2S=CQ:aQ=8Q!tl9w!tlFw!tl/Q!tg'Q=AQ1w!tb,!t]%!tX'D!w}%!sZ&!x-%EQ:`Q3Bg033cS=F!$hi%!t&&xQ5x!tO:5w!#_4&xf0O!%2B&2S=GQ4ZQ3BQ=EO<OBOBS=HO<O6S=I!#i@0!#i:-!#i4:;Q1XQ!yy%J!%<7+=8!{B$!s1$9!#6x'=!%>s%S=L!%<7/=8!%<73=M!%<7/!z}%N!se%pB1!sI$Op-0!w_39JQ6}g034HS=Pg0354S=Q!x}%5]S=RQ2;Q4!xN$SQ!s?'6FS=T!s1&o!w=$j!$F3&=UQ!sZ&VO2S=VO3S=W!s_%!s?'!%HY&S=Xg037PS=Y!sr%89S=Z!x4,[!sW'SO2S=\O3S=]O3S=^!#xd$38bS=_O2!u8+9NS=`!t9'T!s+$!t[+YO2S=aO3!tX1WO2S=b!s:'V!s\4UO2S=cO3S=d!#z&$Q=P!sT']!sq1ZO2S=e!sq-!s/%cQ!uS$Q=[Q=XO3S=fO3S=g!st'_!#9&$!#md$!s9$!#mh'3::S=hQ2;!$ma&f1Q!s615!s6&!s<3!#nF$4O2S=iO4S=jf2!sJ&!s@%3O2S=k!se+!s;%5O2S=lf5!sn'O4!s$'!$o%'!#o+9!s=9g03:XS=m!#o_S!#n\%!xq%ng03;<S=oQ79!#ng&6S=p!#oYI!#pL$lO2S=qQ=og03;cS=r!z+%<FS=s!v^$n!sP&2qO2O3!s3'!s]$tO3!#p/'S=u!tF+!uk<<iS=v!ukV9Q:X!tH&4<O2S=w!tF&S=x!saA=wQ7:g03=MS=y!v_,!#7:$zQ10Q1!-4c&O3S={!uF'7S=|!uFB!s=;!xEW={Q!x53}!x5I!x&$Q!w}$Q!wx&{Q:VO3S=~Q=wO3S>0!wk,>1!uKC!t;At!tu0S>2!suC!x]]=q!t4+3!smX!v2&q!xa&2oO2S>4O3!t'$!xz$!xo%2q!xj$>5!t>+6g03>0S>7!t+7f7O6S>8O7S>9!#yU,!u_^!tv$:V!~:'4O2S>:O3S>;!t`+<!soA>;Q7:!uK-<O3S>=!{2,>>O8!s$'!#zh:pB012Ri2V4__x!#=r$Vi2W4__x!#vN$Wi2X4__x4!s4$Xi2Y4__x5!s4$Yi2Z4__p!#{N$Z!#<85<Lg03>TS>!%X#&>!%GC$;f2!#O4'f5O2f3!#N~+!#H4+!v2$AQ1Vf4!#[l$>BO2Q:gQ!su,C!su&4!#^F'f3O2S>Df6O2S>E!s{,!sM$!#Y2$!t0,5O2S>F!s6'tf5!yG&GQ2sO2f9O2S>HO2!#Gs-f5!ws&IO2S>JQ1VQ>I!#GW%:CO2S>KO!#P6'!s+>12R!s+$V!s+$W!s+$X!s+$!%Oj$Zf0Q3?fIp+01]fHp,1Sp+01^fNf;p+01cp+07Fp+07OO!$#,$;i2[!%E9$6!%EJ$[i2\!s7&!xc%\i2]!s7&!xn%]i2^!s7%7!%%|$^i2_!s7&!%H>$_i2`!s7&!$$A$`i2a!s7&!%G-$ai2b!s7&!%H>$bi2c!s7&!%H>$ci2d!s7&!%GD$dO4i2e2H!tB%ei2f2H!sQ%fi2g3H1!tJ%gi2h3H1!u2%hi2i3H2!tB%ii2j3H!{1&ji2k3H!%It%ki2l3H!%Ke%li2m3H!%H~%mi2n3H!%HL%ni2o3H5!s@%oi2p3H5!s@%pi2q3H6!s@%qi2r3r!t]&ri2s3q!s3&si2t3H6!uF%ti2u3H6!u9%ui2v3H6!v&%v!sm'w3H6!v_%wi2x3r1!ur%xi2y3q!s3&yi2z3H6!t/%zi2{3H6!s@%{i2|3H5!w{%|!tv'}3H5!xX%}i2~2r!sE%~i302q!s2$30i313H5!tt$31i323H5!tt$32i333H5!tt$!vY&oi343H5!tt$34i352r!v1$35i362q!s2%6i373H5!tr$37i383H5!tr$38i393H4!tG%!tY%ni3:3H!%Lp$3:i3;2r!s2%;i3<2q!s2%<i3=3H!%MN$3=i3>3H!%Q{$3>i3?3H!%Qw$3!$,_$mi3@3H!%Qm$3@i3A2r!s_%Ai3B2q!s2%Bi3C3H!%R%$3Ci3D3H!%O7$3Di3E3H!tl%3!$/U$li3F3H!%Qo$3Fi3G2r!tL%Gi3H2q!s2%Hi3I3H!%R'$3Ii3J3H!%PZ$3Ji3K3H!%Px$3!$0'$ki3L3H!%QU$3Li3M2r!sE%Mi3N2q!s2%Ni3O3H!%R3$3Oi3P3H!%RQ$3Pi3Q3H!#7G$3Q!sx$ji3R3H2!tr%Ri3S2r!wy$3Si3T2q!s2%Ti3U3H2!tr%Ui3V3H2!tr%Vi3W3H2!tG%W!sx$ii3X3H2!tr%Xi3Y2r!s2%Yi3Z2q!s2%Zi3[3H2!tr%[i3\3H2!tr%\i3]3H1!tr%]!sx$hi3^3H1!tr%^i3_2r!s_%_i3`2q!s2%`i3a3H1!tr%ai3b3H1!tr%bi3c3H1!uA%c!sx$gi3d3H!|&%3di3e2r!s2%ei3f2q!s2%fi3g2H!tW%gi3h2H!zf%hi3i2H!t7%i!su$fi3j2H!u{%j!s8$0i3k1q!s7$ki3l2H!tL%li3m2H!uy%mi3n2H!u3%n!s[$ei3o1H!s7$oO3O6O8Q2OQ6~!,W@$>LQ>LQ1!,_t$?Q>LO1S>Mg03?1S>!&M7%6JQ1NQ5;O1Q4ZO4g03@7S>OQ>Lf0O2S>PO!#h[%g03@YS>Qf0O1Q5=O3O2i3p2bspB013pO2S>ReQ2OQ!tD/>MQ!t711tQ:ZQ!$L?$KQ9IQ!#R@$!$L5~!$L5PI!$L54IO1O1S>S!$L5@Q9LO3Q!$L''I!$L''I!$L''I!$L'-!s|&TO4Q9NO4S>UQ9{O2S>VQ5:O2!wV&Q!wG,Q!wB&:ZQ>UQ:2O2O3!#XP$!wD%W!$:72:3O4S>Xe!$:7,4Q:Og03AVS>Y!sQ'!w@$2o!#=j%2O!$CT~!$CT~!$CT8!#D6%!%CE2!$CH+!#JUt:V!#G['ZQ!#I893O6S>[O7S>\!#I6'>Z!#GAB!#FY$S>]!uL&1PQ<gf1O2S>^!#Ds%!s3$_!#C_3ZS>`f0Q!%6w$1qO2S>!':H$+06bO!#<a$!$CF~!$CF~!$CF2!$KT~!$KT~!$KT8!%Yqe>4O!%K?A!%z>%oO2!%KG~!%KG~!%KG8!xz7!$&x$HQ3LO1S>bO2S>c!#ff+>b!#ff'!#M]$!sH%d!#fq'>e!s/'f!#fq/>b!#fq3>g!#fq/>dO2S>h!#fq/>i!z[~!z[82!z[65!z[68!z[6;!#6[2+03>!s:$4fP!%vt/>jQ64Q!uc$!s5$kfQ!#wZ$>lQ>ep-0!#7>r>[!#Z@]:VQ>4O3S>mQ:XQ!#Y}'!#7c:4O6S>nO7!$TIJ!s}%!#[7-3L!#[7$o!$TLC!#8G-i3q4__p!#>2$q!vc,1Pf1!#V5+0!#V5%!-vd$f!&G#%!sA$1!sA$Q!{4,!#8p-pB113qf0Q3?Q1s!#8k&CO!#PJ$;!|e-!|q%>!}'-!#3%~!#3%~12Qi3r!%ua%!#I-$ri3s!s7%!#PY%s!$]u~!$]u~!$]uK!}+/!|SW:V!#A,1q!sVD7:Q>m!#aT'!{cA!#@x%1Qf0!#KZ$r!$,5$>p!#]r%12R!&]&$O!#WT$!%^|~!%^|~!%^|2:!#MeI>UQ:0O2!%SW$1!#wg'!#J[<!$fz&2O3S>s!#Jc+!#J`34O4eS>t!#J`,6Q:NQ5{!s|&!$^V%!su'S>uQ>uO3!sn46!sn$v!sn-7Q:MQ!$^\-!'a\&!#KN&dQ:]!#O~&2;!$67+!$^[+!}N~!}N~!}NZ!|_C=o!}7,!|]AS>w!vo+!|`$3!|Q%S>x!|T~!|T~!|TA!$c9&:bO2Q:!'TX$:b!$3[&sQ1V!sE+S>y!#j}%!s=+=9O2S>zO2Q=<Q1sQ>y!s+$zQ==!sL$s!$2w%1s!$2wA=>!{C'!$-A$!w/$!$2S%Q!$-+$!{6~!{6A=JQ=LQ=MQ=O!#DV24f3!#C^0{Q64Q=N!#C^&|f4!#C^%}Q=K!#Dz/m!{f$V!#Dz+4fD!sr1~Q6tQ<l!|3&!#E3$4fJ!sK0?0Q6wfK!t3%?1!|K&>Q4wQ>jQ6zQ>l!|KE!#DyQZ!#CUR1oO1O3S?2!#;H&?3!#w>D!t5C!#;l%!#vB,?4!#DVB!#;q%<gQ1QQ>!#U@%?5!{<%>_Q1Vf1Q!#rr$S?6!#D2-!~Y%p+06gO!$r,-!#Cx4=!}+-!s8%!}D%M!s8-!~p5!~R%F!s8-!~p~!~pApB213r!s+$sO4!#de+!#<XB>VQ5C!#`$D9~O2S?7!#`'-!#;V37O4eS?8!#;V,9Q:L!#;80!t`>KQ1N!,Xm$!tW9!$K^+!tR,!#;z%!#<a+!t6$!&wL,!s/+p+01g!tZ%!sC-!$tM&!s8'!#<v~!#<v~!#<vC>wQ>xf!'K'+O1S?!|s%!#;X~!#;X~!#;X4!xF,!#;]%!s7/!#;b%26Q1V!sO1S?:!#3Q$!sB2=9O2S?;!#;l$26Q?:!s+$;Q==Q26Q26!#;l%26!#;lC!zM5!$C9%!wU+!#;{~!#;{g>{Q>|Q!#;WD!#;F6?0Q6wQ!#;-~!#;-L!$2412|O2S?<O3S?=Q:XQ!#;4,>!#;4,!#:CQ!#WW$!t%$!0%:$S?@O2Q!#:;2!#4K-6c!#:@~!#:@~!#:@_5hQ!'0<,!#:NE?7!$[,$!#sPB8O2S?A!#:N?9O4eS?B!#:N,:Q:K!#N?~!#N?~!#N?W!$?SV!#kE$!#Xg+?C!#DC+m!#Y^W!$@J/?D!y/$!|{EV!$_@&?E!#O^%!%|k%!$9r'?F!|~>3O!%7G~!%7G~!%7G8!$iV'!#We$:8O2Q>uO3O1!{_4:!{_$G!{_-=Q:Jp+05P!sj1<!sj&!sh4=!sh$H!sh-?Q:IQ!#|n+!#;8,|Q5jp+02?!#B1~!#B1~!#B1:]Q!#yu'}!#84%I!yy0^!#yz~!#yz~!#yz~!#yz~!#yz~!#yz6?<!#yzI|!#yz~!#yz~!#yzM>cQ>fQ>gQ!#xM~!#xM~!#xM1>jQ>kQ!#x%,!s%;Q!#xA~!#xA+>n!s@<!#wx85O6S?J!s[R6O6S?K!s[<8!suR8O6S?L!s[R9O6S?M!s[R:O6S?N!s[R;O6S?O!#r~W!#JN$!#|EC<O6S?PO7!s$5!#|UH!t5&!#|BPpB013qi3t4__p3!s4$ti3u4__p4!s4$ui3v4__p5!s4$vi3w4__p6!s4$wi3x4__p7!s4$xi3y4__p8!s4$yi3z4__p9!s4$zi3{5__p10!s5${!|5E!#}k%f2Q1Pf3Q1Pf4Q1Pf5Q1Pf6Q1Pf7Q1Pf8Q1Pf9!#~;%?!/zD$f:O2!s$5!#~A+|!#~AA!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${f0Q3;Q26Q2xQ21Q2wQ1}Q2vQ2uQ2tQ1s!#>#/CO!#5y$!$#6~!$#6~!$#6Cp!#Nz,!#~x~!#~x~!#~x~!#~x5!#Vg'=nO3S?!&]}&S?R!~OBQQ7:Q?=!$#-T!#Vu$3BO2S?SO2S?TQ1VQ?SQ??!$#:+Q!#a,~!#a,~!#a,8!$#5O>!$#5;!#~n??O4eS?U!#~n0HQ!#~8/BQ:G!#~8/jQ4VQ9KQ9K!%+$$!#hH$9KQ!#hB'>S!#h<~!#h<~!#h<K!$P<'j!#h@$V!#|t~!#|t~!#|t;Q9K!%bV3VO1S?WO2S?XO2S?Y!#hZ$9KQ?Y!%1m/9KO2S?ZQ1!y?$?YO2S?[!#hY$!s<+!t&/1H!0[&$?\O2S?]O2S?^O2S?_!#hq$?ZQ?[!s+$_Q==!s/$Z!#hq%?Z!#hqD!zj$!#he%9KO2Q?YQ?^Q!%1+^!%0?'=CQ?XQ?]!%04_!%/['=EQ?WQ?\Q!%/KM=GQ4VQ?\!uW&?\O2!%/;$!#k5~!#k5>;Q1XQ?]O2!$H4+!s4$!#P?$?^!#@X&S?`!s/%!$G~/?]!$G~2!$G{/!y-%a!$G{-!#MI84f4!$$#0bQ64Q!s`$127f5!$$0%cQ?`p!#ld~!#ld~Q!$#]'!$$l/:O1!%%]'S?dO7S?e!#l^+eO8S?f!#laKVf0!'I<$?g!$#}0!s;%h!#En0S?i!#5s-oO1!#Du$j!#lqw!#5c$G!s8-!$$3~!$$3w?A!%FL$1Q4V!#lc>A!$a50!#=`3BO4eS?j!#=N,!%}|'g03C!0=v+g03CMS?kQ1Y!#5c$>KO2!%O]$?l!#=V'!s7&m!}W&!s=%9K!$z`%!sq&Q!sl%>S!sl1n!s[%g03D[S?oQ9!#n7U!#3z-!#4@4!#>B]tf;Q6pO1!~,&!#>F$4f@!#320pQ6mfA!sO$S?q!~m&!#>^+fF!sj&!#>b1fL!sY&r!~dE!}9&!'HU$7@Q7A!$N8%!$=Y6?sQ!|g$?Vp+06e!#lNS!{5%A!s8-!#Fg~!#FgR2!$hQ~!$hQ~!$hQq?D!%4JB!$gd,?D!%0%D!s+$!%/A&!$D/%!}[&t!#7q$f2O!~y&f2!%UP,!#Vi4f0Q1VQ?VQ1ZO2!zF%1`!zK%!$V/-!#N4~!#N4~!#N4+4!#s-0E!#s-%S?u!#6r3FO4eg03F4S?v!#6t$O2S?wO6!s$9g03FUS?x!sj/!&7-%yQ:QO3O4S?yeQ?yg03GbS?z!sB$!tB'JQ>UO3S?{!s[&:F!s/'!&7u&!&8P'!&8b+!&9O&!&:/'!&:Y'!&;+'!s\,!&<%&!&<V+y!#9:&!$uZ8S?|O3S?}f0O4Q!uO+JQ>UQ?}O4S?~eQ?~g03I6S@!/X1/6LQ3iO2S@1!09T3!sD&pO2S@!01_$S@!sG7sO2S@4Q3vO3S@5!sG6yO2S@6Q3zO3S@7!sG6|O2S@8Q3}O3S@9!sG541O2S@:Q42O3S@;!sG64O2S@<Q46O3S@=!sG6:O2S@>Q4;O3S@?!sG6>O2S@@Q4AO3S@A!ts6dO2S@BQ3hO3S@C!sG6IO2S@DQ3SO3S@E!sG6WO2S@FQ3ZO3S@G!sG6]O2S@HQ3bO3S@I!sG5!0Bt%K!0Bd$@JO2S@KQ1N!$|1%J!%Ea%@LQ4wO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2S@VO2S@!tq$XO2p+05EQ@0Q@3Q@Xp+05A!s4$5Q@Wp+05=!s4$7Q@Vp+059!s4$9Q@Up+055!s4$;Q@Tp+051!s4$=Q@Sp+04m!s4$?Q@Rp+04i!s4$AQ@Q!'v5$@0Q@CQ@Pp+04g!s4$EQ@Op+04c!s4$GQ@Np+04_!s4$IQ@Mp+04^!s4$LQ4wp+06FQ1L!%Mz+!s$5!vt,@1Q1N!%%L+L!%%L~!%%LZJ!%%L4!xT$S@YQ!%%LNJ!%%L'J!%%L'J!%%L-!yR%!%%I%@ZQ9|Q9{Q9SQ3mO!}4$[O2O1!#3#-@2!v]&@Z!sN$PO1S@\!sL44!sL-|Q9~!sR$t!sz%]!sT46!sT7_!sT%^!sT48!sT,:1!sD4:!sr7N!sr%_!sT4<!sT645!sT%`!sT4>!sT62|!sT%a!sT4@!t&7@!sT%b!sT4B!u-7f!sT%c!sT4D!sT-}Q@_!&Kk$@d!sO4F!sO1a!sO&e!sO4H!sO1^!sO&f!sO4K!sO-x!sD&!,fi4!s$/S@geQ@geg03IQS@hQ@Z!}1&JQ7G!%4[$J_S@iO2S@jQ!+$N$@iQ1XQ@[O4Q9JQ!s=/3BQ@\!s=6rQ@]!s=6xQ@^!s=6{Q:1!s=540Q@_!s=63Q@`!s=69Q@a!s=6=Q@b!s=5!'N6&@c!t]6HQ@d!s=6VQ@e!s=6\Q@f!t/6KQ9xO4Q6|Q@j!#3%:!s$%S@kO3S@leS@mQ@lQ@!%MQ$!$_o'1qO2S@nO2S@o!s@$!%mM&!+\$$S@p!sP$2s!$XC%@!s'$r!sQ&2uQ1!+]y-!sC$sO2S@t!ss'}!sH$|!sH0uO2S@v!sj'1Q1!+^7,!sH%wO2S@x!sH'!$M+0!sH%yO2S@z!sH'9!sH$!#7&'!sI%{O2S@|!uL/!,q6,2S@!ti%!#7O'!&\p%`!#7#$~O2SA0O2SA1!sh0!#7o'O2SA!%nZ$2!sh2a!sh$A3O2SA4O2SA5!tR1Op+06K!sh%!uQ$!s8+Q!s[%7O2SA8!s[1!#8n&K!t'%9O2SA:Q1VQA9!#[i$A;O2SA<!#>Z$A=O2SA>O2SA?O2SA@O2SAAO2SABO2SACO2SADO2SAEO2!y&$sQ@n!#P,~!#P,H3!#P,56!#P,59!#P,5<!#P,1!$;d'!%6P+e!$;T~!$;T~!$;TL!wd/!x&5!wv~!wvF4fF!#[E/AFQ6zfG!#gH$AG!$5P%!x6+w!x6$H!$55u?3O7SAH!%j+IVQ7:!$TD,AI!%>MIAJ!$-1-?5O2SAK!#fR%qO2SAL!#UU4SAMf0!%+U,!zpCN!yD-!#UL~!#ULl@0Q@rQA!#KD$pQ@q!#3|~!#3|~!#3|8!%FV~!%FV3!$+O$!$\5$5lO2!s704]O2!sB'mO2O3!%iV$!$zl+>[O7SAN!%FfTAO!%Ff+1QQ5nf0O!1PO$APQ!%Fc7AQf0Q1r!'N5$+06f!#7/~!#7/~!#7/~!#7/~!#7//AFQ6zQ!#6o>!s%DQ!$EG~!$EGF!$E+<!$DiV!$DN<!$D3<!$Cp<!$CU<?P!$DLQ=O6SAR!s[R>O6SAS!$8pF!$Dj'!s$;!~{+!#;<Jp!%A:$B013t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${i3|5__p11!s5$|i3}!s5$!#w,$}SAT!zRK!$CdQf:Q1Pf!s]$<!$:_$2s!#R=<Q!#=H6p!$CbW!s+$|!s+$}SAUf0Q38Q30Q2~!$Cw=!#6='AO!#5G$!#>T~!#>T~!#>T8tQADQ@0Q2uQ@s!#>T~!#>T~!#>T~!#>T+?CQ>[!}T-!#=QLV!#=Q+?Ef1O2!#=G9Wf0Q1{!#U1'p+06d!#=K~!#=K~!#=K~!#=K~!#=KcQ!$;049JQ6}!&<=,!&?C%!&;u&Z!y2$XO2SAXQ=bO3Q=\O!&;y&!z~'!&;u+!&;P/!s+&lf6!&:k+!&;I16O2SAY!sG/SAZO4!&<Q33Q=iO4SA[O4!|0[!#=ho!$}fH!&5{%z!&;G&8O2SA\!#HG&!&2d+A]Q?O!#<P3!%ifn!%#?$AO2SA^Q:XQA\!tJ+_Q?P!tDz!&<:,3TO!#S7+`QAR!tA\>3QAS!sdE!whAz!th,!&='&2SAa!tp+b!t,m2!t,+c!t,+d!#A}/SAeO8SAf!&65H!s+$V!s+$W!s+$X!s+$Yi3~4__x!$^o$~p!#B[KSAg!#32J!#Aj3!%,/'1wQ1Xf!+|4%!&4s%!#AZ%!sL%2Af5O2f;!&5,,f7O2SAhf=O2SA!&[w,!~r$jf?!$_1%X!s7%kQAkQ1Vf6!+g1,!s+D!#:^&!&5E93~p!#C9KSAlf0Q>aQ?IQ2DQ3>!$_]4!#ga+!#jh$!#iZ&!#iA+!#<',Ap+06_p+06ap+06e!1a++D2O!#:l$!#CT~!#CT~!#CT8vQACQ@0Q1}Q@u!#h$~!#h$~!#h$9!%-Pt!#3I%!#Z:'!#C_LSAm!}b$!|I$0!#CV3SAnf!,fO+!z4%!$?}6SAo!s/$!#CQ~!#CQ~!#CQ~!#CQ~!#CQJ!#7K8!#CT2b!#CT/AXQ=V!#CI:SAp!#CL>i!&W9-SAq!#CO'=lf3!s@/rO4f!%$H'!#C5[!#Z9~!#Z9HA]Q!$u{0!#@>YA_!#@|^A`!#@|G!#B}b1IO2SAs!#@/'t!#\9:?O6SAu!#[N-e!#@E`p!#[lWSAv!{|N!$wuA!#@P,3!#@P'SAw!$x-0!#@W+4O2f<!s7%Ajf!,^g%>F!&to$QQ1Xf5O2SAxQ1Vf5!,$H-Ay!#@:\!#\GTSAz!#@@/=!$x}:!#@F1!#@=+|!#@=?!#@7~!#@7~!#@7BxQABQ@0Q21Q@w!#@7~!#@7~!#@79AmQAnf!,}K+!x5&!#>>7{!s/$!#>>~!#>>~!#>>~!#>>~!#>>P!#5F8!#=`9!#YC&2Q!#=;%!s=%Aq!&n+0!#=H~!#=H~!#p[=!#p@<!#ZgW2RO2SA|!#Zg3QAS!#p>;!#=On;Q:XQA|!tD+u!#?E^!#>#9@O6SA}!t#]!#?$;AO6SA~!#?$~!#?$G!s+${!s+$|SB0!|rT!#sKGQAwf<O!#s<2!#?\%!$C[$f4O2!#?&&Aj!#?&$PQ>FfBO2Q!#>o~!#>o4!s+$!#t8%SB1!#>{+FQ3<!%9$@!$@B+!#XI8!#?%'^!#X@2O!#8s$!#?%~!#?%~!#?%8zQAAQ@0Q26Q@y!$A<~!$A<~!$A<A!%Uo1a!#rk~!#rk~!#rk~!#rk~!#rkQQ!$A%r>O7SB2!#i?/!#yhGB3!$@T/@O2SB4!$&$7SB5f!|R$!y~O!#37~!#37||QA@Q@0Q29Q@{!%c<$!$8Q~!$8Q~!$8Q[!#<V8!s%+!#]q2!'7J'a!#zY3b!#]x%!#zGP!#GE&8QAY!#zG,!s=,!#zQ$8O2SB6O4!#Gh,!sO97O2SB7O4f3!#^h+4!#^h,B8!#H<]!#GF~!#GF-AS!s@<u!s@<}!s@<~!#3X;!#D[8BO6!sXRCO6!#Ib`!#^O%JO2SB9!#IW2!tC:DO6!#Io2!#IuH!taG!'9B$!yd$:!#KG&yO2SB;!tl%B9!#m;2!#a[sB;!uwBEO6!ucb!t7&:!uB~!uB%!v`&kO2SB!%ib&SB=!uP;F!uPG!za;3!s|;G!s|0!#~9+!#Lt`3~i404__x7pB0140i414__x8!s4$!'5F&!#M>]!s+$}i425__p13!s}$2i43!s5$4!s5$3SB>!#8;e!$B2<Pf=Q1Pf>Q1Pf?Q1Pf@Q1PfA!#fI,f5!$#k&B!#N92!#N?&!sO$7f8O2f6!$#x-9O2SB?fEO2QB?Q1PQ<j!'[w$!s0$J!#f^'8O2SB@QB@Q1Vf8!$#xN!#O#M!$$+$4!sP$41pB!$DKh!st$2!s+$3SBA!#OK+IQ3:!$D]@Q2HQ2GQ!0w@,!$$v9!$jV'!#O]'[p+06\p+06]!$%%9!#A^$!#C\~!#C\~!#C\7A1QA?Q@0Q@}QA0!$],~!$],~!$],~!$],I!$9j$!$\W0!$%HM!#5O$SBB!$\T/2A!$\T&!$F08BCf0Q2D!#p',+06_!&%5~!&%5~!&%5~!&%5^!zR~!zRd>[!$XAF!$AR%C!$@-'!zZ-!seC!+I?'@~!se,!{4JD!$WH/Qf0!tR%2!$m#$@~!%s>6SBEf0Q2B!{;~!{;~!{;J!#6{%5QA>!s/$2QA4!#6{~!#6{~!#6{~!#6{I!#n+$!#6{cF!#6{/!#is&!#7$@Gf0Q2F!#h&,!&97~!&97~!&97~!&97b!#7$~!#7$~!#7$21c!#7$_A3!#7$SH!#7$3!3a5$!#7$$A3!#7$8If0Q2E!{;~!{;~!{;J!#7$%8QA=!s/$6QA7!#ol~!#ol~!#olA1Q!%6'%mO!3WR$!s5,p+06g!#4\~!#4\~!#4\~!#4\~!#4\NQBHQ!}E$!%;M-mO1!x3~!x3~!x3L!}T&!v+$@0QA:QA;!}T~!}T~!}TE!-L2+!xG$1SBJ!%cO$BJp+06h!}U~!}U~!}Um!wz/!x@5!x4^t!x4$P!x4+!%ph'qO1SBK!xO&!#?:~!#?:=?d!#>`,?d!#>-JL!#zW/gO2Q?h!#=x6M!#3Y'BJ!z%^!xm%A!s8-!#3K~!#3KT!%^6:Q!%JE,g03KmSBN!%^2%M!%^2~!%^2ZK!s6+A9!%]{@SBO!%]~1K!%]~'K!%]~'K!%]~-K!%]~-BPQ9nO2SB!+@N$QBQQ1q!$7y'!%Mp&BNQBPQ9oO2SBR!sO&R!sO>pO2SB!3=1%BS!sO>qO2SBT!sO&T!sO>rO2SBU!sO&U!sO>sO2SB!+bA%BV!sO>tO2SB!,~q%BW!sO>uO2SB!+G#$QBX!#Xf$!sO8vO2SB!->z%BY!#I5$!sO8wO2SBZ!sO&Z!sO=:@O2SB[!sO&[Q!4+n%!%\O:SB\eQB\eg03M7SB]!t:$JQ7G!&6~$O2SB^Q5p!&74%9nQ1q!%Y-$!s=0o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9uQ@~O4SB_!s@4vQA3O4SB`!s@4w!s@&a!s@3:@Q1Z!%[V$B^O1SBb!|_;cO2SBdeSBeQBdQ@!#Uy-R!|u,M!|u+M!|u+M!|u/M!#=s$fQ4Sf0O6SBg!x6&!4/D$\O1SBhO!&Ih&2SBiQ1P!t:QBf!&GH&!t0%j!t0&j!#O\%!t$'k!t$XT!s{%!+es%Bl!s{2m!s{XU!s{%n!s{&nQ!uz1o!%Z9$BpO2SBqO2!%d>$NFSBr!t',f0!%R}%2!tN/g03OdSBs!sN1SBt!t9&t!t90eQBieQ@0QBkQBq!t5%Q<SBu!u0,!t5<RZSBv!sN1SB!+f9%Bw!vE0eQBk!t5%mQBpQ2;QBu!v0,!t09QBv!sI1SB!+RE$QBx!t'3m!t'%oQ4!{K$BrQBf!s|;s!sB&SB!+}<%By!v13oe!#<1,!xN2g03T2SBz!#;~%O!#;~~!#;~ZM!%s24!3kK$!%s/N!z}=!#;{'{!~3%3SB|!vi&|!vi0!|%3BzQB{!}b-3SB}!s_&}!xA0!s_:T!sZ%~!sZ&~!sZGU!sZ$C0!sZ%C0!to1!#9:+SC1eQC1eg03U=SC2!xN&N!xN~!xN\L!xN5L!xNESC!xQ3L!xQ+L!xQ+L!#7c-!s|$O4SC!x`%Q!#9C14SQBh!s=6!->S&c!sB6T!s=9U!sp%!#:,+SC5O2SC6eSC7QC6Q@0g03VLSC8!&-R%NQB{Q5pg03WZSC9Q2Zg03XfSC:Q!,Ej$5EO3SC;Q2hO4SC<O4SC=Q1PQ!sh3Q!sc$QC:!,EX%!%ka$!3^<%C>O3SC?!sk&@O4SCA!skA!,E6$3BO3SCB!s^&CO4SCD!tKB>Q34Q!t>%E!s^&FO4SCG!s^B8Q3BQ1KO3SCH!s^&IO4SCJ!#9;$CKO2SCLO2SCMO2SCNQ@!-g=';O2Q1QQ5F!&Cs$!#Vi~!#ViG5!#Vi58!#Vi5;!#QT5>!#QTj!%]~,!$9kE!'<Q15:O2O3SCO!#i$O!tz&A!#4j&1tf1!sq%!#hw5!%^^0h!#cN~!#cN~!#cN~!#cNP;!+GR'CP!&X/+:C!#9%$1R!|'$!wN%SCQ!s/'R!&X2/:C!'y23CS!'y20!}>$T!x>-6SCU!{h37Q4wQ!&X#$!sR$127SCVQ?cQCQp+03:!{t'!&W{,=Q!&W{4@Q!&W{4CQ!&W{0!#rr~!#rr<?!#rjR!|p3E!+[I$X!'YO,!|sO!#rr,!#RJ%!&w<%5E!&RS%!}%9QQ5n!&$y%!}3+m!}30P!{5->!{M-N!s8-!{q%M!s8-!}E5!|y%G!s8-!}E~!}EAp!&XR/!#B;+!&ne$B{!+:O$CW!#4[%!vj%QCW!vk,O2eg03Z2SCXQB{QC;O2eQ!wS$g03[=SCY!#:i&<O3g03[ZSCZ!#;2,g03\dSC[!sL-SC\O4Q!sv&\O2!->,,101eQC=eSC]Q@0QCAQCM!#;6,=O2SC!+5~$tQ5<QC>!tt&SC_!#;D~!#;D~!#;D;!$HT2!~F3!$X&0!s63!%7k'i!%7k-O!+h<[Q>3!$PTe!+dJ'!$-f/SC`O8!$O0YB=Q?K!$On_8!sdE!%PD,><!$Ot_!$OL&!xM5!{I$f2O2SCaQ60QC!&jp%SCb!s/%Q1PQ>Af!'gq&Af7!}g&Xf4!s0&RQ1tf!-Pn$SCc!#5`,!$LQN!+,]+!$KF%!$Jq75<fIp+06cp+06g!$s8%:!ux$!#@Y~!#@Y~!#@Y1SCdQ:fQ:jQ:lQ:mQ:oQ:qQ:sQ:tQ:vQ!,VO1<2Q<6Q<7Q<8Q<9Q<;Q<<Q<=Q<>Q!,;#1<@Q<BQ<CQ<DQ<EQ<FQ<GQ<HQ<IQ!,8$1<KQ<OQ<PQ<RQ<SQ<UQ<VQ<WQ<XQ!,4U1<ZQ<\Q<]Q<^Q<_Q<`Q<aQ<bQ<cQ!,1~0Q<fQ<hQ<iQ<kQ<lQ<mQ<nQ<oQ<qQ<r!#600!#6&-!#5|9CPQCRQCSQCU!$V95!$g?2c!+y19TO2SCeO3SCfQ!+yr$!%F@2Cg!#5MI3!$fw73Q=kO4f2!#5_P!#3:9=xQ?JO7SCh!#3=B!+p7D!t1:?KQ!+m-/!#B>NC>!#B>3SCi!#4aW!$]%0!xN51PQCaf3O2SCjQ!+jZ'3!+jZ+2O2SCkf4O2SClO!+kW+f!48'+f3!+:p$2sO2f7!#CW,3!#=t-m!#4rK!$Z#/!+;Q&Q1Vf\!+lb$Cnf\p,1Sf]f;fbp+06TO!u|%;i44!+9,$!+]q$44i45!s7&5!s7$5i46!s7&6!s7$6i47!s7&7!s7$!+dm$!#4aFe!s+$fpB213d!s+$b!s+$\!s+$S!s+$T!sJ$i!s2$X!s+$[!sJ-]!s+$Y!s+$Z!sP$h!s2$^!s+$a!sz%i483H1!uF%!xa$3_!s+$`!s+$ci493H12!sE$!u|%g!s?$!t`%!s2%!tx$3!tx%hi4:2H!ub%:!s8$!+^K%!s2$!+^E%!s2$k!s+$l!s+$m!s+$!+^-%!s2$oQC_e!#Eg7:0O2SCo!-b9'!#Eg$o!x{,O2SCpe!#Dm&?O2SCq!#Eh%Q!#Ec+@O3Q!#E^/Q!#EY+@O3SCr!#EY+r!#EY2SCseQCAeQ@0QCDQC!'xe1!'jX,!s9$3B!zf+t!#i&%5Q!&GP$Ct!#Em~!#Em~!#Em8!&GP5!$<7~!$<7~!$<7~!$<7P!#<3,!#VM:!#VA~!#VAW!&G9J?Q!#U@\AK!#U2'3BO2SCu!#U5=!&G-'l!#U&~!#U&~!#U&Y!'tC0!#U85~O2SCv!,P>%!#6O&v!#4d+O2!#6L'B!#U3'!#6I,C!#6I=CO3SCw!#6I+w!#T|5DeSCxQ@0QCGQCK!#T|+!-_u$5j!#=-%y!#K}%zO2SC{!tv'y!#>D-|!#6K~!#6K?5}!tw'!#W1&jO2SC}!/Si+Cy!#N,0!}z,!$Ab$4f;!&R0-Q6mf<Q6qO1!$<_-?pQ6tQBK!}x&<Q!%16%wQAG!}x&?!st&L!st1zQ<n!#V58!#V8;!%/2$2O2SC~!#Gn5!%/'H!#Ua]rQ2;QB<!'Q%$D0!#Uo2!#Uj`!#U+F!#Uj<?L!#UjO!sH;d!#V45!%Lzg!xT8!#UW-BO2SD1O2Q!#V;/F!$|B&>Ff8O2SD2QAxQAxQ>J!#V$=!#V-BY!#V4M!#|<'Cyf>p+06dp+06h!$yf/!#5I$;!#5O,!s8%>!#5s,?!s8-!$Bl4!v{%C!s8-!#7S~!#7SESD3Q:e!#5B'D!-&G,5j!#ME'QCy!-#F%!sN'!-&G-D6Q:k!sA,!-&G0D!-&G%D!-&G1D8Q:n!s[,!-&G0!s[%QQD!-&G1D:Q:r!s[,!-&G,Cy!,b&-D<Q:u!sN,!-&G,D5Q5j!sN,>QCy!s=&!#Xx~!#Xx~!#Xxw!s%;!~2,!#XFa2!#XF$!#g#Q!#X#D!#6O:!,JMID0Q=oQ!,J1-D?!#Xx\!#7m:!%c<~!%c<{!%Bt<!#[JEB<Q?<!&?%2D@QAu!%@P?!#[dg!%9gR!{jN!#\J+!#[^$3BO2Q!#\>4!&T_?!%9S,!#\f+|!#\f&?O!$Jf5Q!#\dZp!%7eQ!'qtCCnf!09w+!#]O-!#:3$;pB21!,?}$!,@8$!,@K$!#\{~!#\{Xp!#\t9p!#\mKp!#\ge|!#\g9>O2SDA!#\g0DA!#\g/DB!#MA'EO2SDC!#MD4F!#MD=FO3SDD!#MD'DD!#\g3DEeQCG!#\g$JQ!$g,$C!5O4&!%}l+!'U;'!$7X~!$7X~!$7Xp!'MZ,!#K?E!'u4'!#W3O!,6]&QCu!#W%9!%de1c!#^V~!#^V~!#^V~!#^V~!#^V~!#^VK!%df,!#qkN1K!$5'`B4!#^i'!~{+!zc8!%eJ1h!$4o~!$4o~!$4ok:8O2SDF!--P&!#8E%F!ve,!#^],H!#^]6I!#8?=IO3SDG!#8?+G!#^]5J!$Vk$SDH!$Vp&g03]ASDI!sz/!$cG$!s}$O2SDJQC<Q9JQDJQC@!s/'C!s/'F!s/'IQ6|QDJO1SDK!$Oo,D!t>$MeQDMQ9EQ7GQ7GQ@iQ2;O2SDNQ5wO2SDOQDOQ7GQ!s7$p-0f0!sM+p-0f1g03^PSDP!-vB%5pQ1=Q5wQ!,OJ1U!$SH~!$SHZS!$SH4S!$XpSS!$SE'S!$SE'S!$SE-S!$my-DQf1O2f0O2O1f!-'@$4;1si4<1kn200112S00012114;14<!s:&7!s:&2S12U!~R$7SDRQ5p!w^%Q5p!wY%!$RS$O4Q4ZO4SD!w+$DO!sN6:0Q34O!-n6'O4SDT!sS<9{Q5C!s{+U!sN=~Q1R!sN+V!tK=>!tK4W!sS=8Q3BO4Q4VO4SDX!{2$OO1SDYO3SDZO3SD[O3SD\O3SD]O3SD^g03_[SD_!zR&7yQ!2Ac':`f!-+j&:`O2SD`!#At~!#AtH6!#At59!#At5<!#At5?!#At1!#:K3!#UJ%!#:P'!%D:E=n!#e\&!#9q9Q1!5fZ+3B!+ON~!+ON~!+ON:SDa!y&~!y&~!y&<!#@R@!#VhUg03`lSDbQ!#@L-37O2SDcO3SDdQ:XQ!$XL'!#A:FCOQ=n!,{W%!s7$DdQ!sr%e!$P7+!#A@?Q2!$fu&4Ff0!t\&f!&N{$5:O2SDg!#=p+g!#V=$1tQDf!sQ&!$g7+Rf!1D'$!,?+~!,?+~!,?+;!#=<CP!#=<~!#=<ZN!#=<4N!#=<SN!#=<'N!#=<'N!#=<-N!#=</i!$R1$Dj!,eZ-O2SDkeQ!s&&SDlQ9EQDOQDRQDTQD]Q!#9h'5=Q8;Q5=!$i{'5x!#;3'1SDmfC!#9z%DmO2SDn!#9z~!#9z~!#9z|7;!#9zM!/_1'!#:#~!#:#~!#:#:o!$JYM:eQ!/fR&Dp!#s`+89!#s`+8:!#s`$!sN+q!#s`-rQ:k!sA,s!#s`0q!#s`%q!#s`1tQ:n!s[,u!#s`0q!#s`%q!#s`1vQ:r!s[,w!#s8+8:!#s`/xQ:u!sN,y!#s`,qQ89!sN,zQ8:!s=&!#s`~!#s`~!#s`3<sQ<t!#sf<!~L/!~d,!#jS2!s%%!$MW2V!$M`2Ce!$Mi3XO3SD{Q=]!#6N'!'1GLkf5Q=j!$M@0!&5b95!s65lO4O4!&Vpj!$hX@!&0H$pO2SD|Q7:!$\F+SD!&R8E!#uUbbQ!#A4'A\Q>4O3Q7;O3!-A:5AcO3SD~QD|!-E|-E0!#v+Y!#dLE!&/k%zO2SE1!v3'E2!$/9G!v6bA\!ux-~QE1!uj0!$au+!uSW>;Q:XQ!-?s'!#EoF>;!w\%!#Eo'>!s@'!x/%AcQ:V!x%&!tx,7SE4!$1`~Q2;Q1Pf5Q>BO2!#uo+4F!$1p$2oO!/sg,Q!->p,D!sT,f6!#8h'f4O2SE5f7!-@?3CcQCc!$>/+c!s|-!s6&tQ4Ff5!$as$!/v1'2O2!$anY!$2f21Vfb!#8O$E!0td%f[O2SE7f[fbp,1Sf\fcf:faf9fh!->r&!#<@:p!#a>,i4!0b&%!-8E$4=i4>!s7&!$R$$>!sN$!#tc$!#u;$U!s+$!sx$3I!s+$C!s+$M!s+$N!s+$!#=p$!#sy$@!sJ-D!s+$!#vC,!-7P&!s2$F!sz-J!s+$!#vC,!-7$&!s2$L!s+$!tR%!uL$!#vC/!-6X%!s2$R!s+$!u&%V!s+$!#vC-!-60%!s2$!#wo3!#vC/!-5`%!s2$!#wo/!#Jp@Di!,bk8O2SE8eQ!s&'!#Gi+UQD\Q!#ZS2D!#ZS'D`Q!#TG~!#TG~!#TG~!#TG0Q!#T%$!${s2CO2O3SE9!#5NME9!#T?'!#T1U!#T#'CO2SE:!#3G'E:!#T#$!#St~!#St~!#StfDj!,V=-O2SE;eQ!s&&SE<!{x-VQD[!$[{0!sz7f0!sq+!wM$5!|S+!s\%!4MM$!|U%s!|U~!|U~!|Uw!,tKB!$Vr%!,tKQ>rQ1QQ?S!,tC~!,tC~!,tCN!$V20!#8Y@9~O2!,KL-O2SE=eQ!s&&SE>!{]-WQDZ!#8W+8DQ8GQCz!#YB'Dmf6QDnQDo!/-30QO2SE!/GZ,!$/O+!#R^'C!#R^$!sZ2!/Gf-EA!/,u0!sG$!/Gl0E!/Gl%E!/Gl1EC!/,r0!sa$!/Gr0!sa%QQE!/Gr1EE!/,g0!sa$!/Gx,8C!#Rv-EG!/,g0!sT$!/G~,E@!sC+!sZ,IQ8C!sC';QD4QD6QD7QD8QD9QD:QD;QD<QD=Q!$H61:eQ!09p&E!/HV,8E!vu-F!#VU%!sN'!/HV-ELQ:k!sA,!/HV0E!/HV%E!/HV1ENQ:n!s[,!/HV0!s[%QQE!/HV1EPQ:r!s[,!/HV,8F!v]0RQ:u!sN,!/HV,EKQ8!#GQ'SETQ8F!s=&!#VU~!#VU~!#VU9<uQ<v!#V[h!#Vg5!-wB99WO2SEUO3SEV!'Dn3VQD{!#Vg&!-vy99XO2SEW!#Wl3d!#Wl,f!#g#,!-vs%!&g>MW!#X><!#X@9!$M9,!#XV3!$^X$9O2SEXf9!#XY,9Q=l!s,%!sj09QB7!$+%$!#X{9!sW34QAY!sU$3!sOB9Q!&h_$!$_q]!-w1JB:!#Wf3!-vt&3!,fs$!#Yl%8O2SEY!#U2/Z!$N|ZO!#[-F1nO2SE[!#[-0E\!#[-~!#[-3B:!$Mq$!#[-:aO3QE[!v30]!#['~!w]$KO2SE^!#J9GE^!v]0O7SE_!v]~!vW0=n!vR/D~QE^!vG0`!vG}D!'5a&SEa!'iDG!ujb!|S0!#a,3!'gb`EY!,ar0Ec!#_8e!#cL%cQ>:O3SEd!#PvNd!#_FAa!#_F9!'7|'!#_Nd!'iE$40!s+$1i4?4__x9!s4$?!#_nD!s%/!-xX'!-wa'Bf9O2f5!#_?/f:!&g>$!#A&$!#`M26!$VQ$!#_O/!#`4$5O2SEff:!#`40B?Q1Vf!#p4%Eg!sw/1t!/FS%!sj,6O2SEhf;O!-z95:O2SEif?!si-f:!sa,7O2SEjf<!sa/!sJ$;Q!-yw-!tB$4O2SEkQ1tf9!s3&l!#U[+l!uS1!sN$Q4Ff:f8!#a|O!#b<Y!&jW44?!#bT4!$h_%Em!v;&\O2SEnfHf\fcfjfG!$YA-dfkfMf;fbf:fif9fpp+06W!'Qt-3spB214=!s+$>i4!1E0%!-wR$4@i4!1E&%!-tj$4Ai4!1E&%!-u0$4Bi4!1D|%!-uN$4Ci4!1D|%!-v+$4!#b?$!#c5F!tS$3G!s+$H!s+$!|8%n!s2$:!sJ-!#d1$!#ce~!#ce~!#ce~QDi!,GC8O2SEoeQ!s&'!#R4+XQDY!#R4+!#N|'2|!,Fw%?Wfc!,<Y&W!$Z3~!$Z3J!$+A~!$+AW8Q!,?m%SEp!#9X'!$+LD?\!-bl~!-bl~!-blN!#`M~!#`M~!#`MZ!,UjB!#?&$?QQEp!#?D$!,UuR?T!#:M%?S!yY$!,Ui~!,Ui~!,UiI!#5AA8O2!,?6-O2SEqeQ!s&'?v!#5<$O2O6SEr!,-Y/aOSE!0ob&Di!$Ne%DSQD^O3SEtO3SEueQEuQ5zQ6~!$NZ$EvQEtO2SEwQ1EQEvg03b[SExQ1dg03chSEyQ9fQ7?Q9JQ2ZQ2h!s/Q6|Q2Z!$>80SEzQ9JQ1?Q@iO1Q>OQ@iQ:!#V?%!s<1!-WM+E{!sD6~!sZ7!v_$!s<-!s`7:A!#Vp$!s<&!tn3|g03eCSE}Q2WQ@kQBcQ7FQ!$BL~!$BLVO!$BL4O!&,+EE~O2QDLO5SF0O7Q!y-$F1dQF1g03fUSF2p,2fxQ1dQ!xj%EzQE|!u}&DLp+06R!v#~!v#VP!v#5P!v#FF3Q9L!$EN+P!$EN'P!$EN'P!$EN-P!&0'%F4Q9NQ2!2=e%6QQ2Yg03gfSF5Q9SQ2bO1SF6Q9J!zb$V!0Id%!s4$@c!s/'[!sF-UO1SF7!s7-VO1SF8!s7-WO1SF9!s7-XO1SF:!s7-YO1SF;!t+'\!s/']!s/&:D!sR'!0M\&!s4%x!si,9[!s=,VQ9\!s40]!s40^!s40_!uU,d!s/'^!s/'e!sO-c!sO,f!tf'!s8+_!s/'`!s/'a!s/'b!sj-j!tI0k!s40l!s40m!xo%!~>$3!s$ISF<!sA==Q6|g03i5SF>!#E]$:@O1SF?Q!&H[2nQ1!1?pR!s%-32O1!s$GSF!tM$A!&L:7!s=8p!s=9q!s=9r!s=9s!s=9t!s=/!&L%'!&Kp'!&K_8HQ31!$O1$!&9^3!v`%F@!u`%B!&9k<!sB8T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=89!t&99!t&99!t&99!t&:[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=%!&T6:!s$cSFCQ9JQC9QC;!s/'?!s/'B!s/'E!s/'HQ6|QC9!#5y-SFDQ6|!$tl%C9O2O1SFE!sN'Q!$u/$DOQ@iO2SFFQ5p!s4%QDXQ:!~b&!s=0W!0\g+!sB4VQ:8!s=6UQ9~!s=6T!sp>SQ:2!&X6$FFO1SFG!v41HO9SFIQ?}!#HJ&zQ7Gg03jASFJQ6~!,M9$2SFKQ5pQ!s9,Q!s[$O4SFLO2Q1EQFKg03kPSFM!#AX+7?!#A[%!#D`4F3!#BL'NQ!,NH&8QFLO3dQ7@g03lWSFOQ16f0O1Q16f1O!,2t$EQ16f2O1f1f0O!/H`+m5SFPf3f2O2Q!s/$!-xb$FQ!#a^-QFP!3Nb%!s/$0O2!sh%16f3O1!sA$!#|j&FRQFQ!sB&4O1!t$$!sB&g03m_f2!tO%f0n20!${R&12!s-%0i4E2b2pB014Ei4F2b1!s2$FpB012USFSQ!uR4FRpB114E!s+$FpB1!sO$Tf0Q1<Q2XQ1NQ2WO1SFU!-\5&WO!,d&&FP!sK%!uO$Q1<QFUO2O3d!,Wg$3\SFVf6f5f4f3f2Q:]QEvQEt!s+$!#M/&!$dm$S!$dm~!$dmZQ!s6,!#FF&!7:w$!$dmNQ!#FE'Q!#FE'Q!#FE-!sy$O!$dm%FWf0O3i4G1l!x#$GSFXf1QEx!{C6FNO7f0O6O!1%N/g03nCSFYQFWg03oNSFZQFIO1SF[!zv%PQ!7PC&Q!7P>$40XSF\g041fQ@kg0434O2SF]QF[O2O2Q2hO3SF^!zR$!0va,Uf!}V$_O3SF`!#hO,0!tS$44=SFa!%&`%RQFWQFIO4!0xC:S!#I2%!7?m$SF!1=K-!,Ep$FWg045GSFc!uD&dO2O1g046OSFeQFW!se$g047\SFf!sJ&gO!1&&&!#jo&!0xJ$!0y~/FY!zB&T!zB~!zB\R!zB5R!zBTR!zB+R!zB+R!zB/R!zB0hQ!yB0!xi5!1<+%SFi!xf2Q!xa+SQFh!xa@!1=^%6!1=^%Fj!xa5hQ!xT%QFeQFh!s|&!xB9!1#@F!6Bv%6!6Am$SF!1>x36!6B/E6!6B/7SF!1>x-Fmf0!ys3V!ys~!ys\T!ys5T!ysTT!ys+T!ys+T!ys/T!ys0n!ysCX!#3^$oO3SFp!yv<UQFn!yv@!3qd%6!3p[$SFq!yv5n!yv/n!s|&!yv3!x40W!x4~!x4\U!x45U!x4TU!x4+U!x4+U!x4/U!x40rQF[f1!x451F!#A8$SFs!x=&Y!s5%tO3SFu!x=<VQFr!x=@!#Z|&!2pZ$SFv!x=+!,a2&Fr!x=/r!s|&!x=1!#3,F!6Im%6!6Hd$SF!1Cg36!6H~E6[!um%x!#304y!#30-zf0!yt,Y!yt~!yt\W!yt5W!ytTW!yt+W!yt+W!yt/W!yt0{QF[f3!yt86!vv%|!w,&!3wT%SF}!yq<!v|'Z!v|~!v|\X!v|5X!v|TX!v|+X!v|+X!v|/X!v|0~!|w@!3|{%6!3{r$SG0!{e+!,f~&F~!|w/~!sS%!|w3!x$57!x$$G1!x$&!2tv%SG2!x$<!%0&&[!x$~!x$\Y!x$5Y!x$TY!x$+Y!x$+Y!x$/Y!x$/G3!x$@!2zE%6!2y<$SG!1J8+5!x$&G3!x$-G3!sS%!x$0!#5wF!6Tt%6!6Sk$SG5!#5w3!6T,E6_!x}%6!#5w3G7!#5w,G8f0!y_39!s`%9QG6O3SG:!yV<]!yV&^!yV~!yV\\!yV5\!yVT\!yV+\!yV+\!yV/\!yV0;!yV@!4,;%6!4+2$SG<!xF+!,qT&G;!yV/;!sS%!yV1!wF/^!wF&_!wF~!wF\]!wF5]!wFT]!wF+]!wF+]!wF/]!wF0=!wF@!3#g%6!2~^$SG>!wF+9!wF'=!wF/=!sS%!wF-!}tGa!t4&!7X2$SG?!}t4`!}tF!7XO7SG@!}q,f0!xw,`!xw&a!xw~!xw\_!xw5_O1O1SGA!xzP_!xz+_!xz+_!xz/_!xz0B!xz@!5DV%6!5CM$SG!1Q|+!,z|&!vp%b!vp~!vp\`!vp5!,px$GD!vpP`!vp+`!vp+`!vp/`!vp0E!|'/E!v\%!|'0!w19!3+v%6!3'm$SGF!w1+=Q1N!#~}$GG!sH,O4SGH!-UL+!s{-!sa3!wl+c!wl~!wl\a!wl5!,t|$GI!wlPa!wl+a!wl+a!wl/a!wl0JQF6!wl+!sg$bQ6|QF>O1O3SGK!wtB!1kE%6!1kE%GL!w9+>Q!wl%!1kE&!#4J$ef0O1QGHQFSQ!#iK'cQGG!#iC&b!#iC2c!#iC'GG!#iC0GM!#?k&G!sP$bQ1LQ1M!s2%O2dO3SGNQGGO3SGOQ:]Q1=QGGQ1=!uC;!5K|%6!5Js$SGP!uC+@f0!s?,O4i4H1bpB014HSGQf1Q2cf0O6!s~;e!s~&d!s~&R!s~+?!#82%!s@%O4g048eSGS!#9,C!31j%6!30a$SGT!#9,3!30{E6!30{7SGU!#9,&SGVf!+St$!|e/!v5-!t:&!5ND-!7i:-@O3SGW!tJ01FfB!#D_$X!tS&!5N]5SGYO2SGZf0Q@0QGWQGYQ!-%u%!-<h+f@!-AW$G[Q3oO3SG\!sD3pO2SG]!-AW$G^!sD3sO2SG_!-AT$G`!sD3yO2SGa!-AQ$Gb!sD3|O2SGc!-AN$Gd!sD24!uU$e!-AK$Gf!sD34O2SGg!-AH$Gh!sD3:O2SGi!-AE$Gj!sA0>O2SGk!-A?$GlO2SGmO2SGnO2SGoO2SG!uf$qO2SGrO2SG!uW$t!u-0dO2SGu!-Aa$GvO2SGw!uQ3IO2SGx!-Ac$Gy!sD3WO2SGz!-A`$G{!sA0]O2SG|!-AZ$G}O2SG~O2SH!x1%tQGv!s/$\QGs!}B&!xm%f!7Y8$1=!ss%f0!x<$!|k&H1p+05_QG[f8Q3iQ5z!#p6$Q3iQ9JQ2e!7^N+3TO!7h{%H2!sB32k!sB&Q6|Q2eO1SH3O3O3SH!#b4%O6!tk$^QGr!tk3p!tk2q!tk,5p+05[QG]f8Q3p!tk-pQ!t#2`QGq!t#3s!t#2v!t#,6p+05WQG_f8Q3s!t#-s!t#3bQGp!t#3y!t#2z!t#,7p+05SQGaf8Q3y!t#-y!t#3dQGo!t#3|!t#2}!t#,8p+05OQGcf8Q3|!t#-|!t#3fQGn!t#2!7eT$!t#,42!t#,9p+05KQGef8Q41!t#,41!t#3hQGm!t#34!t#26!t#,:p+05GQGgf8Q44!t#-4!t#3jQGl!t#3:!t#2;!t#,;p+05CQGif8Q4:!t#-:!t#/!sv2>!sv2A!sv,<p+05BQGkf8Q4>!sv->!sv-O!'hi2!x%2d!x%2h!t-,=!-Jc$Guf8Q3d!x%-d!t-0!v%$yQG~!t%3I!t%2S!t%,>!-KX$Gxf8Q3I!t%-I!w&3{QG}!t#3W!t#2Z!t#,?!-LK$Gzf8Q3W!t#-W!w&=3]!sv2b!sv,@p+058QG|f8Q3]!sv-]!w&4QGWe!#:p$f:f1g049?SHAf1QH4Q2gQ7@f0O5O2i4I2Hr!t-$IpB0120O4SHB!sh$!#O}$GVO2ei4J3Hm!$e%$!$b-$\i4K4__r!&=\$K!sh$Ji4L4Hinv!s4$L!0~W$n211100001012!$,O%pB0!sh$M3Hf!tK%M!sSEN2HR!sR$N!sRC!u?$1!sL'0!sL-122000i4O1e!u-$Oi4P5Hacc!uQ%Pi4Q4Hac!uK%Qi4R4Hsok!s4$Ri4S3Hf!&@\$Si4T3Hv!s3%Ti4U5Hpin!sk%Ui4V4Hsc0!s4$Vi4W3Hs!sx%W!tn$]!tn$h!u<A2h!sR$^!ubB^!s+$a!sLBa!s+$b!sLB!#DY$8!vV7!sL,4!/;k$c!sLA3c!u:$g!sLA2g!sR$d!srBd!s+$!srB3!sr%h!sLB!vt$4:!uZB:!sR$i!srBi!u:$f!uZBf!sR$j!srBj!s+$l!sLBl!s+$m!sLBm!s+$n!sLB!12P$e!y&A2e!sR$o!sL?213o!#\1;!2ZQ7Q7?O!2ZRD!2Yy-ei4X2A!wc%X!%Gf$JQ7qO1Q7rQ!2LYF!2L?0ap!2L?-!2Kf-!2KcL!2KI0!sx$!2-A'!2Jp-!2JmL!2JS0!sx$!2,K'!2Iz-!2IwL!2I]0!sx$!#S0'!2I+-!2I%L!2Hg0!sx$!2Hg'!2H6-!2H3L!2Gq0!sx$!2Gq'!2G@-!2G=L!2F{0!sx$!2F{'!2FJ-!2FGL!2F,0!sx$!2F,'!2ET-!2EQL!2E70!sx$!2E7'!2D^-!2D[L!2DA0!sx$!2DA'!2Ch-!2CeL!2CK0!sx$!2CK'!2Br-!2BoL!2BU0!sx$!2BU'!2A|-!2AyL!2A_0!sx$!2A_'!2A--!2A'L!2@i0ap!2@i-!2@8-!2@5L!2?s0!sx$!2?s'!2?B-!2??L!2>}0!sx$!2>}'!2>L-!2>IL!2>/0!sx$!#5v'!2=V-!2=SL!2=90!sx$!#5v'!2<`-!2<]L!2<C0!sx$!#5v'!2;j6!//i+!245&!-ug+!-uy+!-v3'!-vE'!-vW'!-vi'!-v{'!20q3!20P-7?Q:5Q!200/HC!$OT'3SHDO3SHEO3SHFO3SHGO3SHHO3SHIO3SHJO3SHKO3SHLO3SHMO3SHNQ!2#E1H!0Gb0!2#@1Q!2#;':^Q:_Q:cQ!1~D&!&$#NxQ:zQ:{Q:|Q:}Q:~Q;0Q;1Q;2Q!1xT1;4Q;6Q;7Q;8Q;9Q;:Q;;Q;<Q;=Q!1u}1;?Q;AQ;BQ;CQ;DQ;EQ;FQ;GQ;HQ!1sN1;JQ;LQ;MQ;NQ;OQ;PQ;QQ;RQ;SQ!1pw1;UQ;WQ;XQ;YQ;ZQ;[Q;\Q;]Q;^Q!1nH1;`Q;bQ;cQ;dQ;eQ;fQ;gQ;hQ;iQ!1kq1;kQ;mQ;nQ;oQ;pQ;qQ;rQ;sQ;tQ!1iB1;vQ;xQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q!1fk1!%Q?~!%Q?~!%Q?<<wQ<xQ<yQ<zQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q!1Tk$=7Q=;Q!1MaU!00q,!%=Y;!%Qr1!%QY+!%P5-W!#n:%!%QY4!%QN+!1JE-!%QE'!%QCC!%S1'SO3SHO!%R1,]O3SHP!sk+Q!%QIBC~!-4~/!&x126!%Pi76Q=lO4SHQ!&xQ+if6QAZ!%PEJ!1FqCQ!1DsD!'Q_E!0%cV!%Od$7O2SHR!1E12HS!tcD!1C^Z!1C1<>6Q?LO7SHT!'2|[!%K{EHR!%IY&HUQ?MO7SHV!t<+!1A<-!%Gbf!%GHC!%G?'!'TF'Bf6O2f4!%E^0>F!,o;$3QO2SHW!%E_-5Q1tQ>Df!x7$!1xa'Q!%H='!0-E-!s<&7!%En'A!#n0$QQ1tf7!'UA,;!}L$!-2<,!sG%34O2SH!+Dl%HY!&`P%!#qb'!s+G!%EZG!%EH/!#{H'8;O1O1SHZ!+W1$!1@~1QHZ!1A%331!1A-+p+086O!%2U$!%4M$[!s+$!%A0$!%@|$^!s+$_!s+$`!s+$a!s+$b!s+$!13o$!#yh%!&w|-!&vV$!%Ab$!%B:$!%Bj$!%CB$!%Cr$!%DJ$!%Dz$2!-'i$!3f1$q!s+$r!s+$s!s+$!3f:$u!s+$v!sJ-w!s+$x!s+$y!s+$z!s+$!,mG$|!sz-}!s+$~pB21!18v%!14C$!14U$!&hc$!tR$!1:%%!16T$!15V$!17:$!&y>$!%F~4!%I'$<!s+$!%G2-!%F~4A!s+$!|J$!%G2/!%F~4!%H@-!%G2-!%F~4!%H@-!%G2-!%F~4!%H@-!%G2-!%F~4!%H@-!&|b3!%F~/!%H@-!&|b,!19w&!s2$!&|J$!%H@-!s>%!sn%!&|DY!/R<%>ReQ>WeQ!1392HLQ!0gi1HK!/gy07QHJQ!0Rm1HIQ!0?W1HHQ!0701HGQ!06X1HFQ!/i51HE!/i52HDQ!/Rw-!#Hk+Q?lQ5aQ?!39e&@!2-k-Q?m!s=&!/RG'@YO!/RG,!sM'oQ>S!+`@~!+`@9!&v-52!tv&GAO2SH[!ty&QQ1RQH[O2QC!%Aa$R!uH,GI!&o^'!#5n-!%Do+!+-s$4f5!'J_/CVf6!/R`$!&w3$!&wG$pQ6tQ?q!%E%%:Q!'KU%mfG!/S4%!&wK+6yQ6wQ?r!%EA%@!t4&Q!'Km1fR!s`&?Q!/R`&!#6{&71O!/\I%lO!,zU-!}1%!%Af$!%C4$!%C|4!'DDF!%CR$H!s8-!&u+~!&u+KpB214=O2!/H@$m!z6U!y|/!z6%!%K$]!#?+'!+#TB:S!#EqD!#Ab?Aa!%d=0H\!#EZYH\O6!#CS|!-Oa'!,0,1n!#CEK!#C#3?tQ?FQCjf5!#@N?!'Mh,?Q1VQGD!#?|$GDfFp+01Vp+06[O!1UI$!|9%!{7~!{7Ai4Y1!tK$4YpB014YQ4JQ?lO1e!s/$u!0Hf4HCO4eQ!/Sa<Q!/S\9HNO3O4SH]eQH]Q!/SW$!/SG'HCQ?|O3SH^!/Qv5H^O4SH_eQH_Q!/:@$!+]q$!+J~&QC=QCNQ!+3@1C^QC_Q!'~I~!'~I~!'~I~!'~IE!#KX2!-E[;WQ!#So7SH`!#Sp:!,eF-Ha!#Ss34!#Ss74Q=i!'L~T!#3C9=xQ?KO7SHb!#Sed!#RlD!&Xx<!#R'F!#Q7,!'Id&O!+41bB!'In,!x_;!#OC&f3!#Q$$SHcQ!1jC0Ckf5O2SHd!#Pf13!#Pf0SHe!'IT$!1iv&>F!-[y$QQ1tf5!'gL,Hf!#P0]!'I>5!#P007!%EX$Hg!/A@$Hh!+#G%!+#=&QHg!'Ho'26p+06!s\$;O!#69$;pB!'Hy~!'Hy~!'Hy~!'Hy:_eO4QCpeQCqeQ!'}'3!'ml1C{QC|QD3!&;iM!'\y~!'\y~!'\y~!'\y0!~/3!#773!#6z=A[!#7L-!#6hF!#6ID!'[oD!#6I^!%ih:!'[w~!'[w{!,wm<D@QA}O!,u'U!sv:HUQ!-=N/!#9YwB!,o2P!{@U!#:8+QD1Q!#:/,!#9q&!,ntL!#:5'!'\Q+A!$Bt%!s$0!#:g%CO2Q!#:Ur!s+$!,mTMf0QHh!'\vN!#;0;!#:d$!#;0~!#;0~!#;0~!#;0=|eO4QDBeQDCeQ!'[L&!'J1+Q!'H|+!&$c%SQD^Q!'-GNDmfC!&T'&!#L9KDpQDrQDsQDtQDuQDvQDwQDxQDyQ!&}R~!&}R~!&}Rz!#z{?!//k4!#zK-!s/%d!&}JXif6QHQ!&}JG!&K426!&KM&!#zU,O!//m]!&|jF!&{B[E2Q?M!t-F3!#\5Y!#ziF4O2SHi!#zi1!#\j|Hi!#\j&?N!up-!&z?+!#y7oB!+Nd9!#O3,f6Q!#xi/Q4FQ>G!&>R,!#xm-PQAjf9!#y?-7Q1tQE5f8!&?n36!#y<1!#xf+tf6!#xc%jQHj!#OX&QHj!&?p0Hj!&?p%7!+-b$!&?pW!#y0O!s+$t!#P+1G!#P+$k!#`8$E6Q!&{4+QHk!&{7-p+02=p+07B!#y$/!#gSG!s+$!#ul$!&{'~!&{'~!&{'~!&{'+!&zM=!&qe4!&i@YE?QEAQEBQECQEDQEEQEFQEGQEHQ!&f9[EJQELQEMQENQEOQEPQEQQERQESQ!&cb~!&cb~!&cb~!#4_:!#<w=!$8D'EU!$7x2HO!#<w3!&dMAYO2O!2\f'!$9l,Cf!$9l;!s`&ZO2!#>X3!t'+bO3Q!2\7&O!2\9>!#>'7!&c_<:O2f:!#>k,:!-LE$4!sg2:!&bZ'!#?59:!s625!&d5%!#?N3!sO3:QEX!$:=J!&b:\PQ!&aZF!&`5D!&^gD!&]X[Ea!/+0G!&\#D!#@bVAs!#@WQ!&\_,!u]QAt!/-%0!&[H4O!&[Lm!s+$?i4Z5__x!0}D$4Z!#@xP!s%/!$;F'5!$;F+:!-DM$!#@z,f;Q!&Z_0!&[X$7!&[X5Ef!&Zb2EiQ1Vf:!&\D3!&Yz$!&[K%Eh!&Z^0!#jx&;O2f@!#BD-;!sT$jf=!#BD3:!$<Z7=!&[J/Rf<O2fE!#WB$!#B_$:!#B_%lQ1tf!2Zz%Hm!#Bi+m!#Bi1!58A$Ff<f:O!&[[f!#C%S!&[g44Z!#CACO!#CA$n!#CA%mQ!&[y7QHn!&[|92Ep+06Wp+07JO!#Wz$!&\-5!s+$@!s+$A!s+$!{W$4C!s+$!&[O~!&[O~!&[O~!&[Ob!&Zq-!&LN-Q!&L&%!&Ko&!%{&29!&KeT7?Q!&Ke'SHo!#=O&O3SHpQE|Q!&GF+HqdQHqQ!&GA3!sN%!&GA0!&E,$!&DS5Q!&DN%`O1SHrQF=!%@V&QF?QFCQFDQ!&0v,FHO9SHsQH^!#[g&zQ!&-[3!sF$O4SHtO!&-[%Q!&-V1!u@&!&-:-Ht!&-:$Q!&&K8!&##6!sl'!&##6QFYQFWQFZQHsO1SHu!%~u7QF\QF]QHuO!%~a'HvQ!%~G3Q!%~B0Hs!%C`1!%~$7QFc!tJ&w!%bE'!%}v$QFf!s@&x!%}qIFhQ!u80HvQ!%zTB!ts5!%z:7!tk-!%z:%!tc:!$du;F!$q#3!%yx+F!$q#0!uF,n!uF5!%u|A!uF5!%ub7!uF-!%ub%!uF4!tR'rQHu!%r\,HvQ!%r9B!tR5!%qw7!tR-!%qw%!tR2!vj=!$q'3!%q]+!%q%-!%p~$F{QHu!%mx,HvQ!%mX?F~!u85!%j88!u8-!%j8%!u83!t@+!%ip?G3!t@6!%fP7!t@,!%fP&!t@0!vP<!%f60!vP$!%f6'!%eZ-f0!t~'!%e@>G;!t~6!%ax7!t~-!%ax%!t~1!%ax0G=!s~6!%^X7!s~-!%^X%!s~-!u|=?!u|4!%^>'!%]e<GB!td6!%ZB4GE!td/!%W9%!td0!sf/!%Vw2`O1SHyp!%Vw-Hz!%VwJGJQHr!tI$!%SY8!%S?/!t4%!%S?6Hz!%S?/aQHy!%S?&`O!%S?1a!%S?'Hy!%S?/Q!%I+%!%S<$`!%S<,`!%S<$H{QHyO3!%<-%HyQ!%RB$a!%RB3!%R$0!wt$!%R$&Q!%Q{:!%Qa0!sZ$!%Qa'!%Q0,H|!%Q0B!sa$!%Q0'GZf0Q!%<N/H|O!#sV$!%<G&!s2$!%<?%p!%<7Gp!%<0Gp!%<&g!tl$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!%;>~!%;>~!%;>~!%;>~!%;>~!%;>~!%;>~!%;>~!%;>J!8%Z$!%;>Np!%;8'n10214H12001021114O1112!|u%!$&e$0!t]=!4t&6Q7?Q!4sdG!4s3-ei4[2L!&JE$[!&O7$!4ur,6O1O2!%=&J!t`&p+05!4GE%5!%/+$!tz/c!s=,!%a[?5!4GB7!#<x/!%=o1!4bh$!%=10!4a4$!%<K0!4_X$!%;e0!4]|$!%;#0!4\H$!%:A0!4Zl$!%9[08p!%8u4!4W\$!%870!4V$$!%7Q0!4TL$!%6k0!4Rp$!%6,0!4Q<$!%5G0!4O`$!%4a0!4N+$!%3{0!4LP$!%3=0!4Jt$!%2W0!4I@$!%1q0!4Gd$!%13-!$UT&E!%o;%F!%o;~!%o;ZD!%o;4D!%}lSD!%o8'D!%o8'D!%o8-D!%o8-H}O3SH~!%3>%9RQ9UQ9xO4SI0!$iL'!',L~!',LF2l!',L42o!',L52!',L55!',LP!#hi9!$'e@WQ!/{Z7!s[AY!2'a/!#i7B!y'$QQ7gf!-+z%9Tf!9i8-!4:u-fO1p+01`O!2&T~!2&T~!2&T81VQ:ZQH}Q9U!4:p$H}!0wV$!1ES-EQH}QI0O4eQ!15Z$H~O2!$`^-!sG$!$`>$!{I,O3SI1O4SI2eQI2Q!15?1F!#3:%G!#3:~!#3:ZE!#3:4E!#3:SE!#3:'E!#3:'E!#3:-E!#3:-I3O3QI1!$ck0FQI3Q!vc%4eQI4Q!16^1H!%t,$I5!16^7H!%t,$I6!%t,$I7!sG6sO2SI8!%t0$I9!sG6yO2SI:!%t3$I;!sG6|O2SI<!%t6$I!15t3!:'d$SI>!%t9$I?!sG64O2SI@!%t<$IA!sG6:O2SIB!%t?$IC!sG6>O2SID!%tE$IE!ts6dO2SIF!%s{$IG!sG6IO2SIH!%sy$II!sG6WO2SIJ!%s|$IK!sG6]O2SIL!%t&$IM!sG5@JO2SINQ!16P'F!xm$3SIO!-1L$IPO2SIQO2SIRO2SISO2SITO2SIUO2SIVO2SI!tT$XO2SIYO2SIZO2SI[!16P$AQ@0QI7QI[p!16B&I9QIZp!16B&I;QIYp!16B&I=QIXp!16B&I?QIW!16B'IAQIV!16B'ICQIUp+04e!s4$EQITp+04d!s4$GQIS!16B'IIQIR!16B'IKQIQp+04[!s4$MQIPp+04Z!s4$O!16P%B!16PKI5!&/g/H!#3>~!#3>ZF!#3>4F!#3>SF!#3>'F!#3>'F!#3>-F!#3>/\Q!16=4I!15A&I\Q!1654I8!sD-!15}3I:!sD-!15m3I<!sD,!15m4I>!sb-!15]3I@!sD-!15M3IB!sD-!15=3ID!sD-!15,3IF!sD-!14u3IH!sD-!14j3IJ!sD-!14_3IL!sD-!14T3!~,%!sD%!14TJI]eQI]eQ@hQI\!~y&kO3SI^eQI!1?U$oQ1PQ!1/M$!1/1$!1-m$!1-Q$!1-5$!1,p$!1,4$!1+P7GO1O2SI_Q!1+P'G!1+P&I`O2SIa!s[1!zn'!$@}$IbO2SIcQ1VQIb!$j6$IdO2SIe!#4Z%fO2SIgO2SIhO2SIiO2SIjO2SIkO2SIlO2SImO2SIn!1+P~!1+PR!#F^%!'M@02!#Fr55!#Fr58!#Fr2!,c~4!/j5~!/j5~!/j5~!/j5^!wvQ!/bt1!wv+!/bt%QAJQ!1%V1!/h,~!/h,~!/h,@rQInQ!1%V~!1%VO!}&qAOQ!0~L2b!}'~!}'~!}'~!}'~!}'UTQ!0tOS=!0tO~!0tO~!0tOAImQ!0tO~!0tOO!}MrVQ!0rR6`!}Q~!}Q~!}Q~!}Q~!}QUgQ!0c,q=p!/a4&!/a/%!0c,~!0c,~!0c,LI!1R3$!0c,~!0c,K!~2e!0`U~!0`U~!0`U~!0`UK!}TrvQ!0TAn!}Q6!0TA~!0TA~!0TADIkQ!0TA~!0TAO!}Kf!0Sb~!0Sb~!0Sb~!0SbJ!}KqB0Q!0Fit!}Q$Z!#;|2!0Fi~!0Fi~!0FiAIjQ!0Fi~!0FiO!#[Ux!,a&1]!#G&~!#G&~!#G&~!#G&~!#G&OB3Q!0Df6]!#[_~!#[_~!#[_?|QIiQ!0Df-L!x<~!x<~!x<=>Q!0-c~!0-c&=p!$g<%6!'?}$!#L_9!w[%!yY~!yY~!yY:A1QI!2/p$!0-c~!0-cK!#7gpBBQ!0+57[O!/&,~!/&,~!/&,~!/&,O!w|~BDQ!0$v7!w|~!w|~!w|<!0$v'IgQ!0$v~!0$vO!x8rFQ!/~C7Z!}6~!}6~!}6~!}6~!}6U!/pe%!/{+2Z!}6~!}6~!}6AIaQIf!s/$_QI`!#L/~!#L/~!#L/A1!/{+&i!/{+0i!--C~!--C~!--C~!--CV!}E~!}E+!$2%-iO1!x3~!x3~!x3L!}T&eQ!-:}$IcQId!}T~!}T~!}TE!/{+,i!$6j$o!%4N$Iop!1jF~!1jF~!1jFP!x4A!wz/!x@5!x4^!/{+,!x4$?pQ6mQ!/z}'!}UILQ!/y$,Io!w}^!vi%A!s8-!}G~!}GV!/y$FQ!/x{'I!$H]~!$H]ZG!s6+Ib!$HQOG!$HQ'G!$HQ'G!$HQ-G!$HQ/p!/xx$I!,jv%Iq!/v29Ip!/xx$I!7I4%Ir!sO>pO2SIs!sO&s!sO>qO2SI!/l:%It!sO>rO2SIu!sO&u!sO>sO2SIv!sO&v!sO>tO2SI!/lN%Iw!sO>uO2SI!/kr%Ix!/xx9Ip!/xx$I!/kL%Iy!/xO9Ip!/xx$Iz!sO&z!sO=:@O2SI{!sO&{!/xxCI|eQI|eQB]QIpQBcO2SI}eQI}Q!/uF:!4`c:>T!/u7&I!/hm%I~!/r30J0Q1P!s{U!/u/,J1!t$%J1!/t20J2!t$X!/u/$J3!s{&3!s{24!s{X!/u/$J!-h]%J5!uz26!$Jp$J7O2SJ8O2Q!/qd$!s~+f!/qk;!sI0SJ9!t/&9!/qr1J0eQ@0QJ2QJ8Q!/sn%L!t'Bv!sI1SJ:!t'&:!/sn1J2!t'%4QJ7Q!/ts-I!/tsD!t'+;!t'&;!t'3!$Yi$!vA$!v5&>T!v-=!sB%SJ<!su&<!v#36!/ts=QBzQ>U!/qt&J=!sj&=!/qtB>U!/qt/J>!s_&>!/q@B>U!/qt&J?!sZ&?!sZG!/qt$J!,Nv%J@!/qt;JAeQJAeQC2Q9OQC5O2SJBeQJBQ1LQ!-Gq'JQ>UQDKO4SJCeQJC!+pM&!-Ff?!-0KDQ!#;V%E~!#9Q1O!|8+O!|8+O!#9Q-O!#9Q,f1O!-DM/!-DCPO2!+LB+@ZQDYO3SJDeQJDQ5zQEvQDYO2Q!%MA7Ho!+Qb8BOO2QDKO5O7!sv&EdQJE!%Le5o!%Le,!u[$NQC3Q9LQC!%Le0M!%Le%!+j,K!+i}'!+iu'!+im'!+ie'!+i]=9U!t6,9YO1Q!+fO<!%N;1!%N5'!%N@,GO9SJFQI1!x}'!%N@5!sF$O4SJGO!%N@:!w4:C3!w4&SJH!%N\,JG!%N\<DY!+R%/B{f!3Mz%4G!%Nr5!tF$JH!%Nr:B{QFZQJFO1SJI!%Nr>JIO!%Nr'J!:ku$!'ey,!<k05Q!%Bq-NQB{QJF!'kh<O!yB&!<mB3!$_c$B{QFc!tu&KO!%AR%B{!sX%Ff!s@&L!%OEIDiQ!uc0!uF5R!uFBO!sj$!uF>!6cW%6O!uF9DiQ!u>,Di!sP%!u6:!%0OE6!;l4%6P!%0O76!;kBE6S!%0OC!v^+!#5V$R!#5V%F!#H%%F!#GR%JM!v|CT!v|BQQJM!v|@R!%YG,!v|6JM!v|-JM!sy&L!%QN9WQJI!%QN,!t}+FsQF_!tt>R!sa$F!%WB<!%QY'W!t]-!%W:&!t]2QFm!%Ps$DQQJI!%Ps,!t],|QFo!t]>UQFn!t]6!%Td+!%P~'n!t]/!%Td%!t]3!tK2G1QFt!tK>VQFr!tK6!%T]+!$r8&Fr!tK/!%T]%!tK0QFz!%PK$!tK,9Q!+FQ2Q!%Sp3!tK4!%Sp,!$os&F~!tK/!%Sp%!tK1!%SV3!s~5!%SV+!%PV'3!s~-!%SV&!s~-QG8!%Op-\!|O&]!#SW~!#SWZ[!s6,!#]Z&[!$u6S[!#A8'[!#A8'[!#A8-[!#A8,!w%6!%UY+!%Rs';!w%/!%UY%!w%/!sf0!%UA+=!'}v%!84m&SJN!%Rk8!sY/!tA&=!+#[-!%Ut%!+#['!tF7!#4P,!6mg%6_!#4P0!+#U&!'OS&!%S<-JNQGMQ!'~B=!%V&,!'~$%!:N-&pB014H!'}x8!%WR,?!+6j2!%R\;F!#993!83VE6!83V?SJO!%S25!uI-!t7&!:PR-!'}+1!'|{'!:PR5SJPO2!'|x'JP!s/$wQ!'x#Cb!'x#$!'wi$[!'wi=H2QH3O3SJQ!#KE%!'w39b!'w3$!'vu$W!'vu7!si2!'vu3b!'vu$!'v_$S!'v_7!si2!'v_3b!'v_$!'vI$O!'vI7!si2!'vI3b!'vI$!'v3$K!'v37!si2!'v33b!'v3$!'uu$G!'uu7!si2!'uu3b!'uu$!'u_$C!'u_7!si2!'u_3b!'u_$!'uI$?!'uI7!si-!s`2>O2Q!'u3$>!'u37!s`,!#dt3!vk2dO2Q!'tu$=!'tu7!sp/Q!'tu7b!'tu$!'t_$9!'t_7!v&2!'t_3b!'t_$!'tI$5!'tI7!v&<3]O2Q!'t3$4!'t37!v&3!'t30QHAf1QJQ!'t--pB!'t$-O!%^U+JO!%^U~!%^U~!%^U~!%^U~!%^U~!%^U~!%^U~!%^U~!%^U~!%^U~!%^U_!%\v72h!%\vW\2L!xT$4\f0O1n200214H!t_%2!th$!s'$i4]2b!}W%]!s+$!6wwF5!:B`%5!:B`D5!:B`95!:B`G5!:B`E5!:B`Aei4^3AM!#3m$^i4_3AMW!s3$_i4`3AM!#4A$`i4a3AMH!s3$ai4b3AMZ!s3$bi4c2A!sL%ci4d3AP!vO%di4e3AP!-MG$e!s+-d!sR'f2Z8!s2$fi4g3_H!#\w$gi4h2Zs!s2$!}:,0!z88oi4i3_H!#8Y$i!sSEj3_H!&>+$j!sSEk3_H!}{%k!sSEl2_H!sR$!}/+10!{G9i4m2C!vA%m!s+'014!%dE$b!t8C!sL$a!sLH`!}mB!sL%_!sLH^!sL?2!sL'li4n3SSZ!s3$!#3<Boi4o3SS!vT%o!sSEp3SSP!sS$p!sSEq3SSW!sS$q!sSEr3SSS!sS$r!sSEs2TB!sR$s!sREt3RTC!sS$t!sS=i4u2S!|g%ui4v4Hfl!{6%vi4w4SL2!zB%w!yn?!sT%x4SL1!,zi$x!sT+1!sT;y4SL1!1fM$y!uAA4vi4z4SL1!1g1$z!sTE{4SL16!s4${!tXE|4SL15!s4$|!sTE}4SL!1gG%}!tXE~4SL!1h+%~!t&D504SL!3'_$50!t&D514SL!3+D$51!sTE24SL!&Jz$52!sTE33SL!x9$53!u,E43SL!x8$54!sS=i554Hfl!t~%5i563SL!x?$56!t]+!yq855i573SL!x>$57!u2A55i583SL!x=$58!sSE93SL!x<$59!u_A55i5:3SL!x;$5:!t$E;3SL!x:%;!sSE<3SL!v9%<!tUE=3SL!s3%=!sSE>2SL!s2$>!x7C!sX%!wSA4li5?2MZ!sR$?!uNA3oi5@2MH!sR$@!sREA2MP!sR$A!sREB2MW!sR$B!sREC2MS!sR$C!sRED2MF!sR$D!sREE3Hfl!sS$E!sSEF3Hfs!sS$F!sSEG2Hz!sR$G!wz?2!sR$H3P2!y}%Hi5I3P!#7V$5I!x\A3oi5J3P!#7#$5J!sSEK2P!z^%Ki5L3P2!}q%Li5M3P2!}Q%M!yQA3oi5N3P2!}Q%N!tAEO3P2!}Q%O!vQEP3P2!}Q%P!t$EQ3P!#:G$5Q!sSER2P!sR%R!tTES2P!vp%S!sRET2P!w~%T!sRC!vvC!sf?!y;%U4UIN!|k%Ui5V4UPV!tJ%Vi5W4UHD!s4%Wi5X4UST!u:%Xi5Y4UST!xf%Yi5Z3US!s3%Zi5[3US!sN%[!#}}+!tX$7i5\5ub_S8i5]!s/$1i5^8ub_strm1i5_!s2'8i5`6ub_hd2i5a6ub_pv2i5b6ub_inpn30!ui,7115\15]15^15_15`15a15bi5c2UBpB215ci5d3AM!s3%di5e3Kh!}%%ei5f3Kw!s3%f!zeEg3Kwr!sS$g!sSEh3Kin!sS$!#JMD5i3Kh!#3:$!#JMD5j3Kp!sS%!#JMD5k3Kw!sS%k!x~C!#PSBfEQ2Xf!<}`Af!<}]6f!<}Z0SJR!#PJ6f!<}ZBf!<}W7SJS!#PG,!u;F!&Av%W!&Av,WO2dO3Q1=e!uV;JRQH{Q1=eQGNQ1=e!/We0!u1,!t[0i5l4Lil!v~$5li5m4Lai!s4%mi5n4Ln!s4&ni5o3Lhs!s3$oi5p3Lw!s3%pi5q3LIN!s3$qi5r5Lstrm!s5$ri5s3LHD!s3$si5t3LPV!s3$ti5u2LW!s2$ui5v2LS!s2$vi5w3Lsp!s3$wi5x5Hlook!y6$xi5y3Hai!s3$ypB0149i5z2H!#>f$zi5{2HK!s2${i5|3HRI!s3$|!sQ$;!uk$Ti5}4reg!|a%}o").
Qed.

End Walk.
End FXG.
