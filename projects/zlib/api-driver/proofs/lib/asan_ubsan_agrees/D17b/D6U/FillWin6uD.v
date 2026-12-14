                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
(*         (E16 raw deflate,           ): fill_window_correct at wrap 0 or 1 ([rb_wrap], FillWin6uB.rb_run's split). *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uD () := KReplay.lz_vm "#%Q-C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U:FillWin6uA2RI!u+m!s}&Model5fw_wf!t|^!v2@9ds_w_size!t-y<ds_hash!t1a!w774CSTL!sxp5LREGSC9!syZ2E1!ss'Mem5fp_sp!tne6Segs6u8s6u_segs!~K>Z02!|i25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!v/j4fp_S!u4@1!tU=add!tU_8DSLayout8dsl_SIZE!uKnW!vx>t!u+ip_window!v?=mul!zwnPV!u-h6p_prev!tgnHD!tgkhead!tgj7fp_strm!tik!srdZ!yN'z!{Tq5fp_IN!tih5zp_in!#9jk6ZIface7arr_lenI!#3m>!#<8y8cs_input!t,y7ds!y/%!#?Kw6wf_wsr!y>nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inle!v;~ws!#AU72eq!~ro!tD4l!wYy9ds!#>T&!~q~z!u3y>!u3+!#KBq!wD3pl!#75|prev!{s}wmask!yQ~_!t-$!#E#;sub!w\}hs!t&~!x`~head!x`}h!x`}!#T5'!t1q!u8/9!xF$hif!#A7y=!#VH'!t2q!#5J2ins!}+}inser!v?z;!#DP$star!v=z7wf_loo!zb~looka!|t}5wf_sl!t&}m!yQz>ds_match_!xL~5wf_ih!u7y8!{b%_h!#8F}w!#3~}igh_wate!#K>}t!#I1}tota!#I1|7wf_wrap!u6y7ds!t+%8!t+[PropExec4getrK!#n^C!#os,!#JD,4True01!#S$_SymEx2Expr2zw!#d9?3!#Kp9x00I!u~[6CatSim6msteps00!vofmks!#4;\!#iY27s6u_ro!#X0l9!y]&Lz@fill!#K7&high!#t1;4bool00!xU_9!xU%Tac6reg_inC<!v@c!#nc+D3FXG4Walk6x_clobK!u@A2!vll!#_I%3arrC!z[77f_equal!t?s4par!#]/j3z!zng!#s9,3FRM!tj_6MemRel6mapped!spf9!s7$_ou!u^q2LF!xc83notK!#}eB2!#j7g>dsl!#<w-!t]75proj1!t=h;dsl_scalars!swm!#41$A!swh9dsl_prev!sunheadA!#lOg;z!v^j!sw'9zsl!#k#%!|5e4cell!zw<3nat!$-m-!sE7!y|i?!y',!#^G$!{<76eq_in!#{Gh<!{=$!#P4&!sxg=dsl!#Nv,!syg:!v4,!v/88!v/%_r!#]U<ltb!#NIyset!#J-w!t3/:set!#f[r!#<=%8arr_fil!#=>s6wrap32!wY<8ltb_spec!#BZ;8BoolSpec!$-'=>pow_pos_nonnegI!#Hy<!sj=:pow!sf&!#At<list01I4!sj&9micromega:ZM!s1';!t#%!v[$!$:5=!sr%0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE4!sIE!slF2!sIE3K!w'A!uIJ1!x9<8B!v_&!sH6!{H-CZ!sT$Checker_sound!#R}72eq!#S?3!#KR21!t:A=!t:0!sR6!{X&4fi!tS/5Lists7ListDef6Forall02I!#>c^!#O$$8sidecond!#Ov`!st+c_deno!#<d_!#Pj+3mkEC!#@0;app!#51A2!tUi6NoVal!#Ch_!#N^-fam!v=jF0'K!xqo5!st_!#[@,4e!~a%!sto3!u`p1K!$PJ?5Instr;branch_!sX$6!sXT5!sXT1!vPp!stq;!stp4!#LNe<cell_read_at!#A?;6modulo!sF=of_n!sf>9mod_small!#7T5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Jd8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Q1?!#CvF5!#>_H3!#?qD7!#gNd3rdnC!|1i2ed!#\^C1!$^;:?!s<26BvBase=bytes_le_to_ZK!#@3?!#Ii/3!w'D5Psatz!#Cx7!s{;2!s{K6!s{N!#D^6!#J_+!#HaF!ubL5!sOK7!tDF7!#OG75Fals!#OH>=mod_pos_bound!}%69SatDivModCZ_mod!#Ou%!#O|3!#E381!#D=e9scs!#D>n=!tj%_of_rev!#Hr73and!u2a!t=,7pins_ok!#Os<prod00I!#;`n0K!t<A!#wDkvv!vDi8vb_goal!$+El;Lmatch!$8B%b_range!t+x2wb!u+yp!u+~l2pb!xsj3vf!|:j8f!xt'!}1irg!su$!#R@e6region00K!srm!#5sf7flat_ok!#R?<s!#j-`!u&'sok!t5@fs!#7Ei8!w{&!xrj;symex!#Z-$!#zopfwC!tqi4RVal!ynf9sym!$vp%1!{Ygsentry!#:8`!ti5!#[hf3run!y5j!uZ$!ti%!{C<6length!$cr=N00C!$5E?;bv_unsigned!sPA5bv_eq!~ygregs_ok!~\h_reg!#7<jchang!$'J`!st-sr_pins!u\f5sr_i!#6'ginv!w?i4s_pc!snf9mem!#Gjd!vF+_log!{+A4BvWf!#z1;tra!wxh6sr_get!$8Ex5xmem1C3!u]%7tactics<!$6{%_help!#lO9x01C!$>za<!$>z$!vHe!|8,:!$;j$_!$\^n!#zp%9!#zp$_id!#`no8!stp=!#Rc;4lxo!$5==!#}@<6ltb_ge!sFAl!z^~m2!#@bpBSI!z'_!$}A1!$Wh|=MIN_LOOKAHEAD!v~y7pro_ru!$E'y8pro_clob!x/e8Callee6u6c!sxa!$IM<;!$IM,!v-zloop!w5$!u4u!$K[/loop!u9y9body!wH%!vAyexit!zP}7epi!{V~restored!t,y>!#:{%true_In!#cO'!#bu$4List2In!$UB8or00!$>M;sym!u$y@!u$&app_false!t5yC!$T?2!%+^o!$bX/WIN_INIT!$Qk8and_ind!w/9or!sB$!#?}q<!%3k%!$<t$!v}~!v}/b!$hh}block!$hh$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RI := (FillWin6uA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6uA.CSTL ds).
Local Abbreviation LREGS := (FillWin6uA.LREGS S sp ds).
Local Abbreviation LF := (FillWin6uA.LF S sp p ds).
Local Abbreviation moreof := (FillWin6uA.moreof ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6U_LO <= x < IMG6U_HI -> False.

(* [comment removed for export] *)
Local Abbreviation RI_updW := (FillWin6uA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZ := (FillWin6uA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transport := (FillWin6uA.RI_transport mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation RI_lookahead := (FillWin6uA.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6uA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6uA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water := (FillWin6uA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation zst_keep_S := (FillWin6uA.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6uA.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6uA.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6uA.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6uA.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6uA.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6uA.CSTL_set_window ds).
Local Abbreviation RI_updPV := (FillWin6uA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6uA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation CSTL_lookahead := (FillWin6uA.CSTL_lookahead ds).
Local Abbreviation CSTL_ins_h := (FillWin6uA.CSTL_ins_h ds).
Local Abbreviation CSTL_insert := (FillWin6uA.CSTL_insert ds).
Local Abbreviation CSTL_set_head := (FillWin6uA.CSTL_set_head ds).
Local Abbreviation CSTL_set_prev := (FillWin6uA.CSTL_set_prev ds).
Local Abbreviation LREGS_via := (FillWin6uA.LREGS_via S sp ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6uA.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := fail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac cellZ HRI acc name :=
  pose proof (acc s6u_segs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

Local Abbreviation ILREGS := (FillWin6uC.ILREGS p).
Local Abbreviation ILINV := (FillWin6uC.ILINV ds).
Local Abbreviation il_loop := (FillWin6uC.il_loop mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HUB HLFimg).
Local Abbreviation lc_small := (FillWin6uC.lc_small mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation lc_big := (FillWin6uC.lc_big mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation cond_run := (FillWin6uC.cond_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).
Local Abbreviation h_noslide := (FillWin6uA.h_noslide mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation slide_run := (FillWin6uA.slide_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local MEMCPY HUB HLFimg).
Local Abbreviation ns_run := (FillWin6uB.ns_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).
Local Abbreviation rb_run := (FillWin6uB.rb_run mem S sp p zp ds ra regs0 ROM HFW Hwrap HD2 PV2 ROM_local MEMCPY ADLER HUB HINP HLFimg).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma read_buf_bs : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bs : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  destruct (IH (set_insert
       (set_head
          (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
             (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
          (arr_set
             (ds_head
                (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                   (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                      (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
             (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str)))
       (ds_insert
          (set_head
             (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                   (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
             (arr_set
                (ds_head
                   (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                      (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                         (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                            (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
                (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str))) - 1)) (str + 1)) as [E1 E2].
  rewrite E1, E2. dsred. split; reflexivity.
Qed.

Lemma fw_insert_bs : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bs n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

(* zlib 1.4 (                 ): strstart and block_start of the slide, one rewrite per store. The 1.3.1 proof
   projected through the whole chain of stores with dsred inside fill_window_body_BSI; with 1.4's slid store on top
   of the chain that lemma's Qed ran into the cap (b100x: 1200 s; b101x: `Timeout!` at its Qed under a 120 s
   per-sentence limit). Here every projection step is a rewrite with a lemma over a variable state. *)
Lemma fw_slide_ss_bs : forall s w more,
  ds_strstart (fw_slide s w more) = ds_strstart s - w /\ ds_block_start (fw_slide s w more) = ds_block_start s - w.
Proof.
  intros s w more. rewrite fw_slide_eq. unfold fw_slide0. cbv zeta.
  assert (T : forall X H P v, ds_strstart (set_slid (set_prev (set_head X H) P) v) = ds_strstart X
                            /\ ds_block_start (set_slid (set_prev (set_head X H) P) v) = ds_block_start X)
    by (intros; split; reflexivity).
  assert (A : forall (c : bool) X v, ds_strstart (if c then set_insert X v else X) = ds_strstart X
                                   /\ ds_block_start (if c then set_insert X v else X) = ds_block_start X)
    by (intros [|] X v; split; reflexivity).
  match goal with |- context [set_slid (set_prev (set_head ?X ?H) ?P) 1] =>
    destruct (T X H P 1) as [T1 T2]; rewrite T1, T2; clear T1 T2 end.
  match goal with |- context [if ?c then set_insert ?X ?v else ?X] =>
    destruct (A c X v) as [A1 A2]; rewrite A1, A2; clear A1 A2 end.
  split; reflexivity.
Qed.

Lemma fill_window_body_BSI : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    { subst s7. destruct (fw_slide_ss_bs s ws (fw_more s)) as [T1 T2]. rewrite T1, T2. lia. }   (* zlib 1.4 *)
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bs s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bs sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bs s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bs sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition body_clob : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma tail_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more ->
  0 <= more -> more = 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  let s' := fw_insert (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x348)) : word) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s')
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  intros regs m s more HRI HW HK HL H10 H11 H9 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  destruct (rb_run regs m s more HRI HW HK HL H10 H11 H9 ltac:(lia) Hai)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & A9 & Hfr1).
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - destruct (lc_big R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia)
                ltac:(rewrite ES2, EL2; lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & HIL2 & Hfr2).
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWin6uC.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    destruct (il_loop (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B10 & Hfr3).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|].
    split; [rewrite B10, EL3; subst s3; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - destruct (lc_small R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B10 & Hfr2).
    rewrite EL2 in *.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
    split; [rewrite B10; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma body_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom)
                 (mkst R (if brk then ((waddr! (AddrU.f_fill_window + 0x364)) : word) else ((waddr! (AddrU.f_fill_window + 0x348)) : word)) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ (brk = false -> getr R 10 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS H10 Hlook. open_fw. open_wf HW. open_cstl HK.
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWin6uA.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - (* [comment removed for export] *)
    destruct (slide_run regs m s HRI HW HK HL HBS H10 ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A9 & A11 & Hfr1).
    cbv zeta in HRI1, HK1, A11.
    set (s7 := slide_hash (FillWin6uA.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWin6uA.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6uA.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWin6uA.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWin6uA.moreof; rewrite wrap32_id by lia; lia).
    destruct HC7 as (KI7 & KW7 & _).
    destruct (ns_run R1 m1 s7 HRI1 HW7 HK1 HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL2 B10
                  ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                  ltac:(unfold FillWin6uA.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWin6uA.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - (* [comment removed for export] *)
    destruct (h_noslide regs m s HRI HW HK HL H10 ltac:(lia)) as (R1 & Hms1 & HL1 & A9 & A11 & Hfr1).
    destruct (ns_run R1 m s HRI HW HK HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exists R2, m. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m s (moreof s) HRI HW HK HL2 B10
                  ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                  ltac:(unfold FillWin6uA.moreof; lia) ltac:(unfold FillWin6uA.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loop_run : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x364)) : word) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ BSI s' /\ LREGS R
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS H10 Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_run regs m s HRI HW HK HL HBS H10 Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSI s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hlk & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HL1 | exact Hfr1].
  - pose proof (Hlk eq_refl) as A10. specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_look _ _ _ HW) as Vlook.
    destruct (cond_run R1 m1 s1 HRI1 HK1 HL1 Vai1 ltac:(lia) A10) as (R2 & Hms2 & HL2 & B10 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 HBB B10 El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|]. split; [exact HL3|].
      intros x Hx. rewrite (Hfr3 x Hx). rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      exact (Hfr1 x Hx).
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|]. split; [exact HL2|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity). exact (Hfr1 x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wfill_run : forall regs m s off n (raw : Z),
  RI m s -> CSTL s -> (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256) ->
  getr regs 1 = zw raw -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 -> getr regs 12 = zw n ->
  0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R (zw raw) m' s6u_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w')
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s off n raw HRI HK Hwb H1 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  destruct (MEMSET m regs (W + off) 0 n (zw raw) ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia]) ltac:(apply ret_ok_zw; [lia | exact Hraw2])
              H1 H10 H11 H12)
    as (R & m' & Hms & A10 & Hfr & Hfill & Hsame & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  split.
  { eapply (RI_updW m m' s w' off (off + n) HRI HK).
    - apply (same_outside_agree_out m m' (W + off) (W + off + n)); [exact Hsame|]. intros x Hx. cbn. lia.
    - exact Hgr.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 s6u_segs m m' W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfill Hsame
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws));
        cbn [andb]; try reflexivity; lia. }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|]. exact Hfr.
Qed.

Definition x_clob : list reg := [1; 5; 6; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
Lemma xfin1 : forall regs m s init curr,
  RI m s -> CSTL s -> getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) ->
  getr regs 8 = zw init -> getr regs 9 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x3b0)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6u_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init curr HRI HK H2 H18 H8 H9 Hinit Hcurr. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. trim.
  symex s6u_segs fwC 10%nat NoDirs NoReads [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41); (9, EVar 42)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 65537)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; curr] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x3b0)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. replace (curr + init) with (init + curr) by lia.
  split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xfin2 : forall regs m s init,
  RI m s -> CSTL s -> 0 <= ds_high_water s < 2 ^ 63 ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> 0 <= init <= 258 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x3fc)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6u_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HK Hhw H2 H18 H8 Hinit. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. cellS Hz dsl_high_water C5944. trim.
  symex s6u_segs fwC 10%nat NoDirs [RVal (EVar 42)] [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 2 ^ 63)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; ds_high_water s] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x3fc)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xmem1 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s ->
  let curr := ds_strstart s + ds_lookahead s in
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> getr regs 9 = zw curr ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x3b0)) -> getr regs 10 = zw (W + curr) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> curr + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) curr init 0)) (curr + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK curr H2 H18 H8 H9 H1 H10 H11 H12 Hinit Hci s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s curr init (addr! (AddrU.f_fill_window + 0x3b0)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(subst curr; lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin1 R1 m1 _ init curr HRI1 HK1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact H9)
              Hinit ltac:(subst curr; lia))
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma xmem2 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x3fc)) -> getr regs 10 = zw (W + ds_high_water s) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> ds_high_water s + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) (ds_high_water s) init 0)) (ds_high_water s + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK H2 H18 H8 H1 H10 H11 H12 Hinit Hhi s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s (ds_high_water s) init (addr! (AddrU.f_fill_window + 0x3fc)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin2 R1 m1 _ init HRI1 HK1 ltac:(dsred; lia)
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) Hinit)
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Local Ltac xrun dirs s :=
  run 40%nat dirs [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)]
      NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)]
      [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).

Lemma exit_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x364)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' (fill_window_high s) /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6uD ()) [] "#<|[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1Ag003nS1Bg005TS1Cp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006dg008BS1D!sQ$O1g009bS1E!s5&f1O3g00;ES1F!s9$f2O2g00<WS1G!t>-2dsf5O4g00=jg00?7S1Hg00@IS1I!v&11!v?71!s/11!vQ+JO1S1K!s2%LO1!s$'S1MO1S1N!s8,!s<%OQ!t=61Q!sO5PQ!tf91Q1M!sR1O1S1Q!sT78!sJ1R!wJB3HFWO<g00@gS1Sg00ABS1TQ1R!sT$O2S1UQ1T!s3$g00A^S1V!tD'!v&&W!s6$1!s%1!sB&XO1S1Y!s2%ZO1S1[O2S1\O2S1]!ww$B;Q1HQ1OQ1PQ1QQ!t}JQ1SQ1Tg00CGS1^p,1SO2S1_!s:&eS1`p,!uC$DBS1aO2Q1\O!y7%EP!t>Zg00F\S1bQ1^g00G8S1cp,1pO1O2S1dQ1TQ1`Q!s:'g00HFS1eQ1WQ!{%+O2S1f!tZ&S1g!t]$Hc!uu]!tX%J0S1h!tX,i!tX'!s:&Q!tA+!t>$K<!t>cLIS1j!t>,k!t>'!s:&Q!uk&E!uk-l!tP/MU!tPcNdS1m!tP,n!tP'm!wB+P0S1o!tC/Q>!tCcRKS!sI&!tD%qQ1b!tD$!s;'g00SVS1rg00TnS1sg00ULS1tg00VkS1u!v-'1S1vO2S1w!xx+x!tq$XI!y@,!v],!s,$g00Yf!u7WS1yO4!u<'!#30-:!tW%zO1S1{O1S1|!ze1}!sX$!t],!#3l1!s%%{!#3m-~O1S20O1S21O2S2!w=%[3!uJ<Q!ti23!sH/O2S23!s@$E!tQ1!t0%4O1S25O2S26!t5$\PS27!t8C!x6&]lS28Q!wU/29!sk$_MS2:!t}I^g00`iS2;!sn1<O2Q1bQ2<Q1VQ!#5l%9O1S2=O2S2>!zI&bKS2?!t{F`Q29Q!sz%w!s_$cj!s\7f@f>O4g00eFS2@Q1sQ1Df@O1!x>-3g00e`!sc8Af?O4Q!s^&rQ!zt$g<S2AfAO1O2Q1f!sd$h\!sd8Bf@!sd'g00j9S2BfB!#3y$3g00k^!s\8CfA!tB4m:S2CfC!tB%!u/0nX!sk8DfB!tI,107fDO1g011WS2D!zw23O1O2O3g0124!sr8EfC!t_,EfE!zH03g013P!s^8FfD!u?314lS2EfF!u?%!sk06J!sk8GfE!u?-7ifGO1Q2D!{`2!u:,9L!sm8HfF!z^01:lS2FfH!tW%bQ!s2%Q2=!zD%1<!uI9IfG!sm1=mS2GfI!sm%TQ!s2%g01?MS2H!s>%!sv$@o!sv8JfH!}2,1BMS2IfJO1!sY$D0!sY8KfI!{h,HfKO1Q2IfK!zM'2g01E!uz9LfJ!u31FhS2JfL!uz+!s2$Q!}@'1HM!sm8MfK!sm1IiS2KfM!sm+!s2$!sm,KH!sm8NfL!sm1LdS2LfN!sm+!s2$!#31,:O1S2MO2S2NO2O2Q!#5%8fOfM!vq'Q28Q1ufOO1!s{$!#4m8fPfN!tW-Q2;Q1ufP!#4a$O!tZ&O!uE&Q!#4I8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1t!s:-!v@$N!v@9RfP!v@1OdQ1ufR!ti%P!ti&PQ!v-%g01QF!sn8SfQ!sn1RdS2QfS!zs+!s2$Q1WO2O2fPQ!#J?3V!se%2@Q1<g01TBS2RfWg01UIS2SQ15!wf$8O1S2Tg01UlS2UO3S2V!td$VHS2Wp,1SO1O3!sn+Q2RfWQ!sd&WQ!sW%XO2Q2WQ2D!tK$!#<E3JO1S2YO1S2Z!#<E%2[O2S2\O1S2]!t';I!#Io&7O1S2^!s^%_!t@&`!t@%!#G6$!t?-1!#Jw,!s8/4O1S2aO1S2bO1S2cO!#K8/O1S2dO2O1S2e!t]>1Q!tU'f!tU&g!tU&!x+'O1S2h!uGA2!t[&i!sT%j!sp&k!sp&I!#K+,2lO1S2m!t`AiO1S2nO1S2o!sq&p!wT&=O1S2q!t\@!v1%rO1S2s!sd&t!tW&WO1S2u!sd=!vg%v!s\&w!u50!w=%9O1S2x!v~'yO1S2z!sv>ZO1S2{!sv&|!xN'!vz,g01WR!t&&!s},}!w}%~O3!v@<YO1S30O1S31!t+%32!t|,!w0%33O3O2!s$1g01X0S34Q1=Q1=Q34Q1A!s%$Sg01XJS35Q1Hg01YSS36p,2fxfZ!tG$;!zN41!zW4!s+/XO1S37O1S3!#V{$39!s,%:O!zc2O1S3;!u9&<fYg01ZZS3=O5Q!tO'1!tO42!tX-!s2-!t2%!sy%>!t23?!t2&@f0Q3=O5S3A!w~%!#XGU0g01[kS3BfXO1O;!xl01Q!#3@$]O3S3CQ16Q15O1S3DQ2@g01]OS3Eg01]oS3F!so$_<S3G!w`$`YS3HO3S3I!su,3f1O2S3JQ2Rf\!s2%KO3!#Zb$i201rpB1120!xL%i212m'pB0121O2i221R!s3$2O2f0!sz,YQ2V!yC$!#5_7Z!u7,!s>3`O2Q!#3S3ZQ!#38$h!s>5!~^$m!s>5!~'$q!s>5!}]$u!s>5!}?$z!s>5!|_$!|40ZQ!{n$!{a7!sc0[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;Q!~77Q!~2$!|\+^Q3<f]!{i$Q!{i_Q3Bf\!{d'3CQ3DQ!zv+!zm%`f1O2!zj'!ze/!z_'!zZ7]!w_:^!w_:^!w_:^!w_:^!w_:^!w_:^!w_:^!w_7^!w_<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!yxGbQ3<fa!yxi`!yx@d!yxWa!wE:b!wE:b!wE:b!wE:b!wE:b!wE:b!wE7b!wE:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!yDGfQ3<fe!yDid!yD@h!yDWe!w':f!w':f!w':f!w':f!w':f!w'7f!w'8!s]/g!te:g!te:g!te:g!te:g!te7g!te5!xhGjQ3<fi!xhih!xh@l!xhWi!vi:j!vi:j!vi:j!vi:j!vi7j!vi6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!x4GnQ3<fm!x4il!x4@p!x4Wm!vO:n!vO:n!vO:n!vO7n!vO4!sY/o!t1:o!t1:o!t17o!t11!wXGrQ3<fq!wXip!wX@t!wXWq!v5:r!v5:r!v57r!v52!sW/s!so:s!so7s!so/!v|GvQ3<fu!v|it!v|@x!v|Wu!us:v!us7v!us0!sU/w!sU7w!sU,!vHGzQ3<fy!vHix!vH@|!vHWy!uY7z!uY,fvQ!$-,&y!v<,!#mT%Q2Afz!#i]&3!sC4C!sC'!#_&'!sJ5E!sJ'E!sJ2g01a9S3L!#es%zO1O1Q1v!si/2QfzO1Q2Q!t,7D!sB$!tI/!s?&!t@$!t>/O!#?'+!x>Ep+01@Q3<f~!xAi}!xA?p+01B!xDR!wa-|!wa?}!waF}!wa9Q!w\+}!w\9}!w\>}!w\;}!w\<!u35~!u3F~!u3C~!u39~!u3>~!u3;~!u39!ygJDQ3<p+01C!yjh!yL$!ymCF!ym[Cp+01A!wFE!tT'!wI?!sJ'!wL5!s@&!wO;!sE'!wR7!sB+!wU6!tt8C!ttFC!tt<C!ttAC!tt>C!tt7!yIJH!yI&G!yIlF!yICJ!yI[!uc$E!w+FF!w+<F!w+AF!w+>F!w+8!tK5G!tK<G!tKAG!tK>G!tK5!xOJL!xO&K!xOlJ!xOCN!xOQ!v[/I!v[<J!v[AJ!v[>J!v[6!t+2K!t+AK!t+>K!t+3!w_JP!w_&O!w_lN!w_CR!}0T!v<%M!v<AN!v<>N!v<4!sc2O!sc>O!sc1!vwJT!vw&S!vwlR!vwCV!#5%T!us$Q!us>R!us1g01bMg01bjQ1sO1Q!#5m&O1!|L,S!#wC$MQ1vf9O6!su'rQ1sQ3MO2Q1wO3!v9%!v+Up+01U!v~$!v&$g01d?S3N!$B;-!v%$!sx%!ss'+01UO9!sV%eJS3O!t;&!t,/+01!$,^$g01f[S3P!s8$!$+Z+RO2S3QQ1R!x7%!sF&p,1SQ1a!s:0!$Jd'!#F+'!s?+h!s?;!$HL'l!s?2m!s?'o!s?$g01geS3Rg01i2!vU3dsO4S3S!vr&!uG$!z3%<g01jBS3T!wS$@!sG%f0O1g01j[S3UQ1?O1S3VO3O1S3WQ!sP++01Xf1O1Q!sB%!#zC&31x!yw$3!w\,V!$35$!s$1!|;JZ!|;&Y!|;lX!|;C\!|;N!yv5X!yv4W!yv$Q!yq;Y!$4Q$!xE%YQ!y_4Y!y_6Y!y_;Y!y_;Y!y_;Y!y_4Q3RQ!yA/Y!yA'Q!xm2[!xm4!xh3Y!xh8!v'>Z!v'/Z!v'5Z!v'6Z!v';Z!v';Z!v';Z!v'DZ!v';\!v'DZ!v'5!{kJ^!{k&]!{kl\!{kC!#}eN!x;;\!x;/]!x;5]!x;6]!x;;]!x;;]!x;;]!x;D]!x;;_!x;D]!x;6!tH+^!ub5^!ub6^!ub;^!ub;^!ub;^!ubD^!ub;`!ubD^!ub3!zuJb!zu&a!zul`!zuC!#~bN!vX%`!wr5a!wr6a!wr;a!wr;a!wr;a!wrDa!wr;c!wrDa!wr4!tF+b!uM6b!uM;b!uM;b!uM;b!uMDb!uM;d!uMDb!uM1!z?Jf!z?&e!z?ld!z?Ch!z?Td!w]6e!w];e!w];e!w];e!w]De!w];g!w]De!w]1g01k=!#AG2f!#AG'+01eg01lQS3Xg01llS3Y!sTAO8!#FW$n=S3ZQ1H!sH'!sD&!#Hb%oNS3[!sD;20]S3\!sD<1lS3]!sD'!vI+!x{&1S!#L#%eO1O6g023=S3^!sr,2zp!sG-4!u}'f=O3O9g024LS3_!t',!$Nh2!$Er0!$NP$S3`O1S3a!$Ec-bO2S3cg025TS3dQ!s%7g0263S3e!sW%fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lQ2L!u&'5g026R!wK3g!wK/fQ3XQ!wo5!sJ1!wo$Q!wj+g!s?,!#>A$[!s?;\!s?;!w['g!w[<fO1O6Q!wV+g!wV/f!wV0>O3O9Q!wQ+g!wQ2L!vT%mO2S3nQ3lQ2B!sj'5g027gS3oQ1s!s=&gO1Q1s!st,iQ!s[$f0O5i241z!~?$4f0Q1fp+01TO6!sR,h!sR%Q1f!t$$8C!vt3i!vt/h!w@9!sJ1!w@2i!s?,!w@1!s?4\!s?;!w@'i!w@<h!w@1i!w@/h!w@0@!w@1i!$WU62n!{Q,pO2S3qQ3hQ2H!st'5g029U!u|3j!u|/i!vH9!sJ1!vH2j!s?,!vH1!s?4\!s?;!vH'j!vH<i!vH1j!vH/i!vH0A!vH1j!vH8r!vH,rO2S3s!vH$I!st'5g02:h!u|3k!u|/j!vH9!sJ1!vH2k!s?,!vH1!s?4\!s?;!vH'k!vH<j!vH1k!vH/j!vH0B!vH1k!vH'2[O2S3t!|n$!$}W&5g02<8S3uQ1sQ1f!}o$!#>yF20!#>y%o!#>yfEQ1Bg02<VS3v!#6{%nO1f2O2!sB%Q!s=/!$j<$!s3'!xK%nO1O2S3wO2g02=3S3xg02>XS3y!sD$g02@9S3zQ1sQ2A!sa'3wg02ARS3{!t4$sQ3vQ!$b1+!$YQ%S3|Q2Df2Q3wO2S3}O2Q3|Q3}n010!s#$20000S3~O1Q1^O5O2Q1`Q3wQ3~O!u6=3wQ3|O2S40O2Q3xQ!tv&Q!tq3!s[,!ts/!t^$!sA+O2S41Q2DQ40!s;12O2Q41Q42!tz243!tz+S44!vm$LQ44O1Q43O2O2!si$!sZ-100!s401!sG6!#C{?22!#C{J!#8j$g02BiS45!uE&k!#CS$2g02CKS46!$mY$!s@/Q1TQ1f!s;,O2!w8,!sJ'O3!s:,l!s^'3EQ!sv/m!sv7m!sv%!{|H3!{|%22!{|,S47!|#af3!y[221!{k-!s3$!{k$21!xe%8!yi-21!yi/!sR$48!yb0!{E$Q1fQ48O2S49!{F%49!yJ3:!{F048Q4:!{F6!ti'48!{F&;!t[A!s[,!{F1!wD+!uK'<!{G$;!s;1=O2Q4<Q4=!t{3>!{G-?!{G'?O1Q4>!{G&21!{G?S4@!sJ6!{JA5!{J7S4A!{M7f1!z2,n!z2'!{V+o!#5:-o!#5:'o!uk%BO2!zr0oO1Q!s;$1TQ4B!s;,!{j/!sJ'!{j-20!y[/0!y[+0!#Kx$!|$2!yP&!t4&8!wM/!|$J7!|$&6!#8~jf3!yo,5!yo05!uP/5!uP+5!v^%C!{e:CO2S4D!{e&D!yh3E!{e1CQ4E!{e7!tI&4C!{e&F!{e/!tt5!s[,!{e;!u'&G!{e$F!s;1HO2Q4GQ4H!t{3I!{e-J!{e'JO1Q4I!{e'5!{e?!{OA9!#TpK!{L,22!wZ/2!wZ+2!u@%K!{e&!uo$!sM+3!sM+3!sM%LO2S4M!vy$!z[&!s4'1T!w}$M!{[%!s<&!{T&!s{14!s{+4!s{%N!xa$!{X/4D!s{0D!{JL;!{J&:!{J$S4O!#8O%P!{P]!yR'9!yR09!vl/9!uH+9!uH%Q!{H:QO2S4R!{H&R!yK3S!{H1QQ4S!xE$!xz@=f!t@$T!#5N4U!y$>!wX16!u6+6!u6%VO2S4W!xU&5!u7,!sX+7!sX+7!sX%XO2S4YO2S4Z!x2&3|Q4Y!#4]%Y!xN&v!s<'S4[O3S4\!v=0!t++8!t++8!t+%]O2S4^O2S4_!y;,!vb$O2S4`!t2$R!~O&a!v@$s!sz3;!sz+;!sz%bO2S4c!wl%f1!st$c!wX3dO3!vO%!tr5:!sv+:!sv%eO2S4fO2S4gg02CoS4hQ1WQ1[O2S4iQ1bQ1^Q1WO2S4j!%/4%1[O2!s?'\O2!x/+!tJ$k!sK'!sY$lg02DWS4mg02E3S4n!t&%f1O3pB0000i252Ha!xU$5S4oQ4lQ4m!si'!t'/!sF$pQ!tl%2=O2S4qQ!ta+2=!ta+2>!ta3r!s|&!tL%!z9$!tL&!tF's!tF02>O2S4t!tI1u!tI'MO2S4v!tI-M!tI,NO2S4w!tL1x!tL1M!tL5y!tL1!sk$z!tL1{Q1s!s%%g02EWS4|g02F7S4}O1g02FcS4~Q!s3&GCS50!sP%GaS51Q1sf2O2S52f1Q!s5%3O2S53O4S54g02H?S55Q1s!sd$H]S56g02IAS57!s;'IlS58g02JKS59Q59g02JkS5:g02KKS5;Q!sQ&Q58Q!sG$Q!sB%oS5<!tX%LZS5=Q1s!{T%5>g02M=S5?g02MdS5@!sL%NGS5AQ1sQ!sR%!yZ$5Bg02NjS5C!s9$!u1$DO3S5Eg02OMS5F!sW$!sD%!%S#%2S5G!s9'1!s9+HO3S5IO3S5JO4g02P0S5KO7Q3UQ59O1Q56!u>7Q!uU9Q!uP$Q5JQ5?Q5>O4Q5KO7S5L!su,!s^Ag02PPS5M!sc,O8O8g02Q7!s^,:O2S5Ng02QYf0f2g02RKS5OQ3Eg02ReS5PO2S5QQ2@!s9%SEf0f2O2Q5PO3dg02T!$2N$^f1O!x^$Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zj$9i2:4__x!#7=$:i2;4__x3!s4$;!z`+!#4#,eQ1Wf0O2S5SQ1`f1!zF%TO2S5U!|D%!sL+!wh$VQ1`f2!z]%!xj$X!#7$$!#5q+!sR$!sl$YQ1`f3f4O2S5ZO2S5[Q3|!#9E,!|L'9!s+$:!s+$;f0!#5T%BO1!#5h%!$I</f7f;O5S5\i2<7__arith!v#$<i2=7__sat26!s7$=i2>!s7&7!s7$>i2?!s7&8!s7$?i2@!s7&9!s7$@i2A!s7%30!s7$Ai2B!s7&1!s7$Bi2C1H!vn$Cf0O1Q1TQ4f!|B&]Q4iQ4kQ4oQ4pQ4qQ4rQ4sQ4uQ4vQ4xQ4yQ!#3-,Q4|!~o$Q!~w&Q54Q!~D&!{8EMQ5J!zS&Q5NQ5R!yD%!y8%!y/%!y#%!xw%!xo3!wu%5UQ5U!wW$!wKRO3!w9%!w-%!v{%!vp%!ve%!vZ%!vO%!vJ,i2D1bn200212D000010211000!s'$i2E2b!w<%E!s+$D!tt&4Y!#A$%4[!#=|$!#<;15^O3Q!#ht$4^Q!#]|K=!#CX%<!#T~,5_!#CUd;!#CU/;O1Q4bQ3{f2!#Bc0bf2!#BbD?!#Q/75`!#YV<S5aQ!#a$$!v&>!u]{f2!#Kb&5b!u[%Q4c!u\&!u'?g02TPS5cg02U1S5dg02V?S5e!#cl$29g02WKS5fp+02:g02XUS5g!#:-$Y2S5hQ1sp,1SQ!s0$Q2\!s/&!#y>'!s5&h!s51j!s51m!s51!v$%!s6,!{a'!s6'E!s61!#Ly$8!s6,H!s62!#EL&Q4|!~6$O3!s$9g02YRS5i!s0$Z_S5j!w%&8O1!$S,$!s0%C!s0'!$DP&2!%iX$4g02[jS5kO4S5lO3S5mg02]4S5ng02^BS5oQ!#vG9!s%UlO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69Q3bQ3lQ!uGA!sR%:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO4S6DQ5hQ5dQ5nQ69Q3mQ3lg02_PS6EQ5oQ!sZ%FQ6FO2S6GO4S6H!sX%g02`^S6IQ3Hg02alS6JQ6CQ!sJ%K!s|1pQ3h!u6&!tI%LO1S6MO4S6N!sP1r!sP-!sK$OO1S6PO4S6Q!sP&!tA$Q!t<&EQ6PQ6MO2S6RO4S6S!su02[!vW&!v2%TO4S6U!sm/g02b^S6V!so$RQ6TO2S6WQ!sP%X!sP2cPS6YQ6Tg02dBS6ZQ1^O1O4S6[!th1YQ6WQ!sE-\!sE,5PQ6Vg02ePS6]Q2Mg02f^S6^Q6GQ6RO2S6_O2S6`Q6ZQ3|O1S6aO4S6bQ4|Q5dO1O3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lg02glS6m!#3j&Q3cQ!#~]&!|p%!s0'fB!#6P%!sB,!#<0'!s9%9O1f0O!#BD$4!#>BJ!#><31Q1sf1O2S6n!#>FIDQ5MQ5D!#>FGS6o!u,+f0!t}%1!s>$pf!#ms%2?O1O1!#=pLg02i<S6q!v7/!%ZV$eQ2Tg02i\S6r!#3+$6sO2S6tO2S6uO2g02j<S6v!s`-6ug02j_S6wQ1!%Z3'!sD'O2S6x!#\`+!sV%O2S6!$sv%!sC3!tU-Q2!zz$zO2S6{O2S6|!tM$kJS6}Q6xQ6y!s+$|g02l3S6~!s4$xQ5Op-0Q6xO2O3g02lYS70Q!#Gc'1sf!#P&$3!s4%!#:&$m>Q1bf1f0O2O1i2F1y!sJ$F!sP%S71!yt7Q5O!yr0O2Q6uQ6{g02m\S72!tC'!s%/V!tO0!s19V!sS&!t,$g02nBS73!ty+neS74Q1V!t|&4O2i2G1m!sc$Gi2H1n!s1$HS75!vh$W!tu&1WO2S76Q6tQ6zQ!tl9e!tlFe!tl/Q!tg'Q74Q1e!tb,!t]%!tX'7!x<%!vO'TO2S78Q6s!z&%oIS79g02onS7:!t\,6rQ6r!tT:7:!sr&6rf0O!#?|&3S7;!~h$TQ78O<OBOBS7<O<O6!~8H!#W&$!z-$7=!#W&+6z!#W&'6{!#XM17>!#W#/6z!#W#37?!#W#/!sh0!sF$!#GO$!#3X1!#3N-!#S?7g030MS7A!#S[U!#UT$^O2S7Bg0311S7C!#49+S7D!#4iD?g031XS7E!s7$BQ1;O3S7F!si+GO7S7H!#T['7HO8!#59A7I!td$!#3E%f0O2S7JQ1bf0!#ZR$7K!#35$!sE%1O2S7L!}i$!%d{%!#QJ-S7M!#5n'AO1p+01bO2!#5sLi2I!#PG%!s[%Ii2J!s7&!#MS$JO4O3O6O8Q34Q4~!$[r$7NQ7NQ!$du%>Q7NO1S7Og032;S7P!#:J%:!%]r$g033AS7QQ!#G?$;Q5g!vh$!#G5~!#G5P9O!#G50!s6-!#iK&!#G5BQ5iO3Q!#G''9!#G''9!#G''9!#G'-!%^;$7RO4S7SQ5kO4S7TQ69O2S7UQ3bO2O1Q3lO4g034KQ7N!y<%V!$ew&g034mS7Wf0O1Q7QQ7TQ6CO2O3O2i2K2bs!z%$KO2eQ!#Kf+Q5lQ6DO4eS7XQ5cQ5dQ5mQ6HQ6kQ!#?H-!$:^%Q!%bv-!#S[,2S7Yf@Q!$1#-!#?L$7Y!#?E+S7Z!#?HZ!#?>K!#`>$DQ5DO3S7[Q5MQ5E!#?LG!u&,1`f0!vz%\Q5S!#?T&f!%u4,!#?QNS7]Q6qQ1f!#>6$7^Q6v!s4%Q!#>o-1fO2S7_Q1b!sQ,`O2S7aQ1SQ!s?,{O2S7bO2S7cQ6}Q7_Q7`!s+$bQ6~!s/$_!#>@%7_O2O3Q!#>;<71!wq$f!#;g&f!#=W&Q!#9'$S7d!wvH7=Q7>Q7?Q7@p-!t<'5hQ4}g035jg036VS7eQ1sQ3eO2S7fg037?S7gg037kS7!|f$7fQ!sJ&hO2S7iO3g038TS7jO2O2S7k!sy%Q7gQ!sW&!sT%!vV$l!s:1dQ3e!zT%mQ7fO3S7nO3S7oQ7jO2S7p!yv'O3S7qO3!#FG+!u4$!s+02f2g039@S7!$o=$O4S7sf2Q!s5-tf1!s5/u!#:YAQ!#:T]|O2S7vQ!#:O0wg039^S7x!sf7f4O6S7yO7S7z!#h[B!tgW7BQ5?!#j,&8O2S7{!|}+!}`E7{Q5EO3Q7CQ!#<;+0Q1Z!wb%|!#i3&!#jf+!trZ7C!~f/!tg@EQ5?Q!#=c'O7S7}O8!#=WB!s+$:i2L4__p!#iG$LS7~!{v,!~G&|f0O2S80f2O2S81!s=$bQ1^!s6%!$7I$`f2Q5VO!&8\%83!#>8,Q5Y!#Bk$5Y!#>72!#ha6LS84f0Q22!$VW,!#4r&p+025p+02:O5!#4|L!s+$I!s+$!#>D/!#><-7OQ!#>/2Q7UQ3m!#:`'Q!#:T+Q!#:O0G!#:O$!#:I&S85!#:L3HO4S86e!#:L,KQ6j!#i6M!#Qu3!~H'!}}/87!}}C!#DTDQ!#sv%BQ5GO3S88!z?'!#q|H!si%!#:p$G!si$!#r&'!zKGS89!z:'bf0!yh&bf1!#om$!z-$:!#Dg0!yP%S8;!#;2-!#Sg+f@!#j[NQ1bQ7Q!wx$CO2S8<!s4'GO2S8=!#?m5KO4eS8>!xG-NQ6i!#?m/!$P2+!#QA$!s0'f?!#X7&!sB+!#X7+!#CG&!#?p,8?!yFH6oQ!#Vb$Hp!#VbTS8@Q6q!t`/!#U1,6rQ3hO1S8AO2S8BO2S8!vD$DQ6v!sY-8C!#>c/!s?+O2S8EQ1b!sQ0O2S8FO2S8GQ1SQ!sF3!tL/1I!&,3$8HO2S8IO2S8JO2S8!}$$LQ6}Q8EQ8F!s+$KQ6~!s/$E!#?>%8E!#?>D!wi6!#R[&!u9,Q8CQ8JQ!#V#^!#U:'76Q8BQ8I!#U/_!#TV'78Q8AQ8HQ79Q!#TAK;Q3hQ8H!u^&8HO2!#T1%8MO<O6S8N!z2=hQ1WQ!wO%O!#T$+8I!#T$'8J!#T$18P!#T$/8I!#T$38Q!#T$/!sh0!sF$R!{R/!#:H,!s%$!#BK8gO2S8S!s:'l!#B;$8TO3!#B8$8U!s^:iO2S8V!s:'i!s/%g03:BS8W!s1&k!tH$WO2S8XQ7mO3!t+&YO3O3S8Z!t1$!#C@+O3S8[!#C@>!s+$!#7w%f4!#c'%4O2S8\O4f4!#8:-]!s51^f!sw22!sF1_f4!t,5!sP%3!sP/!s$%S8`!#9A`!#LB'CQ1sQ2ZO2S8aO3S8bQ7C!#9Z,!sE%^O2S8cO3S8d!#DP&8e!$,]_!#Au$8a!su+f!#Dwy7C!u;'bO2S8g!t?+h!saA8g!#G8/O7S8i!tqZ!#Gk96O6S8j!tTBc!tT$=!u7$1O2S8k!u7+lO7S8m!#FCB!#\iG!#GO09O1O3S8n!uq-oO8S8pO8O8S8q!#>iH!s+$;i2M4__x4!s4$M!s+$L!~u3!#Ev$0f3O2S8r!#?;%TQ1^!|h%sQ1SQ8sQ1Tf4!#~d$S8tQ1Sf7!s9$!v6&uO2S8v!sQ'bf4!&EC%S8!$:=%S8x!#5C0y!$0B:!s+$M!#Fk$f0Q1}!#Z>%AO1Q2G!s0'!#@[,Hp!#^T+ep+0!$ku$gp+025O9!#=tL!s+$!#G/Yp!#G/$h!#G/>M!#G/2z!#Af3NO4S8{!#G/-QQ6h!#Af/!$gP+!#<{$!s0'f>!#Af&!sB+!#Af+!#]w&!#Af-|!#AfP!si$!#AfS}Q6q!t`-!#@`$~Q6v!s;0!#AH0!$FQ,90Q1b!sf39!s@$2Q1SQ!sF4JO2S93O2S94Q6}Q90Q91!s+$3Q6~!s/$0!#A&%90!#A&E!w,5!#A&&!ts,!#A&%!#>Q%95!vu<8OQ8PQ8QQ!#==O!#<R'!#=;-8YO3S96O3S97O3S98!#<81S99!#<6'!#:Jg8a!#_f$9:Q7CQ!#9~+9;!#7<CD!#7^Y!#8qH!#:b'O7S9<!t9+!#6+%9=!#6+N!#5|D3f0O2S9>Q5VO2S9?Q7L!#5u-5O2O2S9@Q!#5C19A!#5CM!#4}&!#5C8!#5a&!#5C~!#5CBr!#5CEP!#5C19B!#5C3QO4S9C!#5C-SQ6g!$?\l!#U:\!#B}$H!#U:$9D!#U:VI!#U/O!z>%!z+-bf0!#U'$1O2S9E!#U>&5W!#U56!ya%!#R3-!#7U+!#UB,<O4!y6MQ1bQ!#U7+RO2!#U45SO4eS9F!x/-UQ6f!#:L/!$wk/!s/+f=!#mn&!s@+!#kp'!sI'!#:H+9G!#:HO!$y%'!#:GN9HQ6q!t],6uO2S9IQ6v!s:/!#lL0!t5'2S9JQ1b!sc3!{[$!~|$!sE3{O2S9MO2S9NQ6}Q9JQ9K!s+$MQ6~!s/$J!#:B&J!#l^E!v{3!#lj&!tn+!#lp09O!#lp\!#:<4!#O_&Q8SQ7nO3O3S9P!#:'1!#kR@3!#Ms+!s2/S9Q!#Nq'!#NQ&3!#On73Q53!sb3RO4O!~hb!$T|'K!xR%S!#a4/7{O3S9T!~x4!#MSr9S!#<X'U!#L8:5O6S9V!tT|5?!#nX,9W!#R8I9T!#lr%!#l_&S9X!#lb-HO8S9Y!#kLJ!#=6,LS9Z!#=30b!#j{%S9[!}U+f3O2S9\f4!#k0$!#kM,!$U%$!sE$]!#kW%!sJ%9\Q1bf3!#kK8!#=S<LS9^f!#E]$!$&}&!$'f$9_!s8-!#|P,!#57&Bp+01bp+02:O7!#4YL!s+$!#=OX2[!#kuET!#=O2`!#8F3UO4S9a!#=O-XQ6e!#3]F!#Fj;96!#3;F!~Q'2!s6&8\!#Z:0f1!~j$S9b!~Za!$VN$!#Y|1iO2S9cO3S9dQ9DO3!$_o/!}2xv!~`$c!t1'8jO7S9e!#?mK7C!}E'IQ5D!#n%'S9f!},V!#G=:bQ2DQ9]Q9E!$tM&!#um'4O2S9gf5O2S9hQ1Tf2Q1`Q5Z!#VD%9i!|lF!#GA+22!#UJ3!#@w0!|g+8p+023!|bOQ1T!#@x&TO2S9j!s4'WO2S9kO2S9l!{l4XO4S9m!{l/[Q6d!{lN!$;$S!y\;9W!#8i:3O6S9nO7S9o!yM'g03;TS9p!{}VDQ5MQ7B!#FX&6!y[H!yI+!#{]&0O!#FT%q!$I6%1Q1^O3g03<8S9r!y':Lf0Q1g!xS+p+028!#tjO!%R-%sQ!xL,!$N{%2S9sO3O1!xP4[O4eS9t!xP-\Q6c!xPJ!#U,B!#T|&8W!s+$XQ7lO3Q7nO3S9uO3S9v!#5h:!#54g9d!#y~,DO3S9w!#5%Q9e!#?W}H!tS'!{?:7O6S9x!ts-!{7XF!s+-D!#OT%yQ5HO3S9z!{S4S9{!#67\i2N4__p!#<F$N!y66!#6H'1`!$JR$S9|!#6Q&9h!|M,4O2S9}f7!$ne'!#6R$5O2!|U$Q!|P1S9~!#6dL!s+$N!|w%!#6m/!#Jy'!#6v5!#6m%!}G%9!}GXkQ!}7%S:0!}:4\O4S:1!#6d-!$Xu'g03<US:2Q2DQ7YQ1`!#`>-H!s0&O2O2S:3Q2N!$L_H!#7:1!#?C%!$?QH!zz%!$3-'!y?;Q4wf!$m1$<S:4!vJ/S:5!vM;S:6O3S:7!#Q7+6qQ!uN$O2S:8!#yL$:8!#F<%S:9!#g4&!v:19!v:+9!v:'!#{S$bf0!z&$!z^$!$[=Gg03=<S:;!t13?!y>/O2S:<O2S:=!tx&>!u4&:=O2Q4z!uB,!sl2A!#lH-O2O2!#Hf5S:?!|N,!#[Pr!#D2$EQ9DO3S:@!$|e0:A!#BdI!#H/$[Q5IO3S:B!sl0!#[aZQ2DQ5SQ9EO2S:!%<o%:D!s?&1`f1f!w=$EQ5WO2S:F!xF&!#[|AA!#b<-!$z@,:O4S:G!zm%!zj/!zg;!s+$I!z\$:!xb&HQ6v!s4%!}:H:>Q!xGa!wd/!xiV9D!$>Z/S:I!#x4B!#TwE:!#9@&!sSA:B!$?Q2:J!#9kP!vW,:D!#i+'!~G$K!#x&%!#pw'DQ8:Q5ZO2S:L!#3G%L!$?&F!yKFp+01e!$?+TO3O!uU%C!#4}%3|O2eQ!$9-+`O2S:M!s4'aO2S:N!#bx5bO4eg03=mS:O!#9-$O2S:PO6!s$7g03>NS:Q!sh/!$l:%DQ6lO3O4S:ReQ:Rg03?[S:S!sy$!t@':Q7TO3S:T!s['b!s/'!$m%'!$mQ'!$n''!$n^'!$o1&!$o_+!$p:&!$pm'!$qB&Q6D!#;A&O3O3S:U!$VT$S:V!$Va+S:WO3S:Xf0O4Q!uJ+:Q7TQ:XO4S:YeQ:Yg03@oS:ZQ2!&]X%p+02<Q2VO2S:[!'1Y9!sJ&XO2S:\!'3p$:]!sG6!wj$^Q2eO3S:_!sG6gO2S:`Q2hO3S:a!sG6kO2S:bQ2mO3S:c!sG6pO2S:dQ2qO3S:e!sG6tO2S:fQ2uO3S:g!sG6wO2S:hQ2zO3S:i!sG6|O2S:jQ2~O3S:k!sG53!|b$lQ3!w;$mQ4!yy$nO2S:oO2S:!tq$qO2S:rO2S:sO2S:!td$u!%\g$RQ:ZQ:]Q:up+01N!s4$_Q:tp+01J!s4$aQ:sp+01F!s4$cQ:rp+01B!s4$eQ:qf}!s1$gQ:pfy!s1$iQ:ofu!s1$kQ:nfq!s1$mQ4mfpQ2U!$4,&!s$/!uO,!xf$Q!$_h'<!$_h~!$_hX:O!$_h0!s6-I!s6'!$_hP:O!$_h&!s0$C!s0'!$_h'!%dK$4S:v!$_e$:wQ69O2!|%1:\!vX&:wQ5oQ6:O1S:x!sL4^!sL,6EQ69Q6ZQ2d!#AZ$y!sT4`!sT-F!sD4b!sD-ZQ2lO1S:z!sL4d!sL1=O1S:{!sL4f!sL01WO1S:|!sL4h!sr1yO1S:}!sL4j!uZ1F!sR$}!uZ%~!sT4l!tH1!'Dq';0!sQ&4mO2!s$5S;1eQ;1eg03AJS;2Q:w!zp&hg03BXS;3!$?#$C8S;4O2S;5g03DFS;6Q1sQ;4Q2TQ69O4Q5hQ;5Q!s=+1WQ:x!s=52_Q:y!s=6fQ6F!s=6jQ:z!s=6oQ:{!s=6sQ:|!s=6vQ:}!s=6{Q:~!s=531Q;0O4Q4|Q;5!{c9S;7O3S;8eS;9Q;8Q:ZQ1SQ1_Q!&2+&!&#s7!s%~!s%B24!%u8&!s$yS;:O1S;;O2S;<O2S;=!v-$!#AR'\O2S;>Q1bQ2\Q!sM%?O2S;@!sM&!#w{1!sH%AO2S;B!so'!%QD$h!sH0CO2S;D!sH'k!sH$j!sH0EO2S;F!sH'n!sH$m!sH0GO2S;H!sH'!'m{$!#6N'!sI%IO2S;J!uH0!$k`-;K!s[$!#U6+!'Py$~!v7%LO2S;MO2S;N!sh1E!sh-O!sh$E!sh120!sh%PO2S;QO2S;R!vt1Lp!%Up';SQ!#pB';!sh&2Q;!'n4$;TO2S;UO2S;V!sh1H!sh-WQ!$R,';O1Q!tE%XO2S;Y!s[1I!s[-ZQ!$8@'!s[,[O2S;\!#=Z$;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;g!|]$_Q;<!#f}~!#f}:7DQ9nO7S;h!#Kn+D!#erHS;i!#eu+7Jf!v@$jQ7L!#eV4S;kf0!#Jo$!#3771Q3`!|o1!'wy&S;!%B4$+02<!#f1O!#ji~!#ji:n!#z~I!$IK$;l!$'#$!#{-,O7S;n!$2IO!sp%!}n$o!#Q&&;p!x/Kq!x/+f1!#OV%0Q!wB+O2S;r!$2Z$!t0%s!xH7tf0Q1_!wkXO4S;uQ:ZQ;@Q;f!s/$>Q;?!x&~!x&<!w2A!$p<$RO2!$P#/!|H$!wtI!$QD%@!xo02[O2S;vO3S;w!#ZuNLS;x!#p#,TQ1R!#p#&!#TL'f1!t,&y!#Z]5LS;zf0Q1]!%Ks$+02=!|j~!|j~!|j-D!|W2!w^I;wQ5?Q!|I+!wEK{!|F1f0!$+9'bQ;y!|<$!w;7|f0Q1U!w;YO4S;}!|1$BQ;eQ:ZQ9JQ;A!wR~:Q!#xG+!#8cM!$tS&9q!#8Y8<0!#w44;!z=v!#p2+!$+W+u!$Kq2<!#kt,!$|Ww!$&f$!$zc+7y!$'v[9VQ!$4u/;p!#`kOL!s+$NS<2!#sG0!$&P&1O2f!$4<$f!'w0%f1!$xn%!{B'f2!{A-S<3!#`q9!#rj%S<4f0Q1d!#rm8p+026!xj%6!xjMO4S<5!{l$DQ;dQ:ZQ1iQ;C!$I-J!{iU!#3{@B!#8^0!|;MS<6!wC$T!%g[%!|92S<7f0!#Iu'p,3PV2O!%;yMS<8!v1H<2Q!wk%i!wk2h!wk2:!wkS9!wk$FQ;c!wk$kQ;E!t`I6Q!ur%j!ur+HD!urR:!#3$S<!$}T2!$8;&1Q7tO4!#?:}!+0J&S<;Q7CQ8c!#3/h!#E^H8d!#EV3!#3dc<!#3d6!u\%!#3i'!#3@D=f0Q1kQ26!#P5-j!zS,5p+029!zSS>!zS$HQ;b!zS$nQ;!$ODH;iQ!#L/+!&]`,!#L4,37O1S<?!#L,%<@!#L,&<A!&K2+!$3=S!#L2~!#L2h<@!#L25!yZ0!#>sG<B!#KO6!vd+O2Q!#KB7<Cf0Q1n!w$]O4S<D!y'$JQ;a!y'$qQ;I!y'Qx!#Y8+p+027!#@Z~!s%,!$f$:!$Rs/oO3S<EO3!$|?%Q!$RuF!$Ff2!s6'5Q53O4O4f5!s?5!s631Q1sf5O2S<FO4S<G!$GF&!t56!sd58\O4S<H!t8$!$H-,!$SXf2Q!&~K$S<IQ5M!s<'7O2S<J!#=[2!t5X!&&~,<?O2S<K!s4&38O2S<L!|:%<I!t;J!#~q\<L!#Q['x!uKb!sw&K!u&a!$<:98O6S<M!#3zI<J!$>e$!#:N<!s$%!$;lRi2O4__x5!s4$O!#:n0!$;u7!%f|&4f1O3Q1T!$;K'!$UX&!{b$Of7O2Q<OQ1Sf:Q1bQ1`!$kn$S<P!#G{,5!#P>0!s+;!#;p0!$<&-O!#<&0Qf0!#fX%!+Og$!&#Y$O1S<RQ2>O!+A=/!sC-SO2Q<R!+At$!s=+Q1w!#54+f^p+01`p+01a!$V>'7O<!#5ELO4S<TQ:ZQ;NQ;`!s/$KQ;M!#d#~!#d#;w!#Z]0!#R?K<U!#Yr+80f1!#I33!#:;&V!$PG1p+026!#Y^~!#Y^~!#Y^0!%,a'!#Y^J!#c4/LO2!#YfP<W!#Yf321!|M'1!sw$!wG7Xf0Q1}!wG^O4S<Y!zd$RQ;_!s/$OQ;Q!#b~~!#b~W!#JZ$!#bv9!{?M!$ca'!#I'/!#b8&!{K9[f0!#Ht/p+025!{K~!{K~!{K3!#e{%5!zl,!{SWP!se+S<\!wPK]!{V55!{V-P!{V9^f0Q23!wR^O4S<!{M%VQ;^!s/$SQ;U!#G5P!#w>&B!$hZ%!s5,p+01c!y2~!y2k7G!xXXT!#5,S`!xU/!%pa$!xN$T!xN9a!#Q9%^!vq,!v}`O4S<b!xT$YQ;]!s/$WQ;X!#_3J1sQ7q!#Y-;!#Jk@2Q7s!$8R%!wmB!%Aq,!#4xI:S<c!tn&1SQ7LQ1T!%{O%!#4s7:S<df0!%-o%!&BD/p+01h!voOS<!$nGT!#hk+7!#hk3f!#Ne79R!$zV/1Q9QO4S<g!vhD!$^rC!%Gp[9VQ8l!|C-<\O8O8S<h!#HZS!$lS1!%Ce%2O2S<i!$Ja$9\Q1Sf5Q1Tf3!%CG$<j!|H%3!$&o$<k!#G`-S<l!#Gi?!%C,/!&H%/!xw1!%4Y+6!$lLNO4!|f$\Q4m!s/$ZQ;[p+01`!y?T1!%%6697O3S<m!yP4n!yP+!%<0D!%;MD!%::,!yP;m!xj0S<oO8S<p!#NIT!xs7sQ9?Q!${k%T!&Q}$O2S<qQ1Sf6Q!xl$!xb'S<!$b`%S<s!#MPE!%:U/!~Z$G!xu6I!xu3h!xu%8!xuP!$G%8!$G,&!#PH&g03DfS<t!$G/%=!$G/~!$G/X;O!$G/0!s6-!$5/'!$G/P;!$G/';!$G/';!$G/-;O1O1O4!$G+$<uQ68O2S<v!#|^$<vQ;;!#AS$!$6u,<tQ<uQ6:O2S<w!sO&w!sO>;O2S<x!sO&x!sO><O2S<y!sO&y!sO>=O2S<!&3r%<z!sO>>O2S<{!sO&{!sO>?O2S<|!sO&|!sO>@O2S<}!sO&}!#N/$!sO8AO2S<~!sO&~!#F'$!sO8BO2S=0!sO%=0!#@z$!sO8LO2S=1!sO&1!sx>OO2S=!#FQ$Q=2!sO'!$HB8O2O2S=3eQ=3eg03F0S=4Q<uQ5hQ;3!%d@$O2S=5Q;6!%dN%68Q;;O4S=6Q5hQ!s@0:!s@&7!s@4;!s@&8!s@4<!s@&9!s@4=!s@&:!s@4>!s@&;!s@4?!s@&<!s@4@Q;LO4S==!s@4AQ;PO4S=>!s@4BQ;TO4S=?!s@4L!sZ&@!s@4O!s@&AQ4|Q=5O1S=B!}c;S=CO2S=DeQ=DQ:Z!~w$!x:'!}y+=!}y+=!}y+=!}y/=O1O1S=EQ3ef0O6S=F!xi&FQ1IQ1zO1S=GO!$a3$123S=!$E:$!t:O=E!&&H&!t0%!%h|%=I!#MS%!t$'J!t$Xf!s{%!#Hs$Q=K!s{2L!s{Xg!s{%!&o|%=MQ!uz1N!$DC$=!|:$PO2!$Pg$G?S=Q!t',f0O!&Ae%!tN/g03H]S=R!sN1S=S!t9&S!t90eQ=HeQ:ZQ=JQ=P!t5%J5S=T!u0,!t5<KSS=U!sN1S=!%x'$Q=V!vE0eQ=J!t5%LQ=OQ1sQ=T!v0,!t09Q=U!sI1S=W!t'&W!t'3L!t'%NQ4m!t'$QQ=E!s|;R!sB&S=X!su&X!v13Ne!#=K,!xN2g03LkS=Y!#=>%?!#=>~!#=>X=!#=>1=!#=>1=!#=>DS=Z!#=A1!{3=O4S=[!#=8$=\!~D%3S=]!vz&]!vz0!|:3=YQ=\!}s-3S=^!s_&^!xR0!s_:f!sZ%_!sZ&_!sZGg!sZ%`!sZ&`!to1!#9~+S=aeQ=aeg03N6S=b!x_&>!x_~!x_Z<!x_2<!x_2<!#BwS<!x\+<!x\+<!#7|-<!#7|$cO4S=d!xk&eQ!#9d13eQ=GO4!s=4!x]%Q25!sB6f!s=9g!sp%!#:K+S=fO2S=geS=hQ=gQ:Zg03OES=i!$n;%>Q=\Q;6g03PSS=jQ3Eg03Q_S=k!&_d%!$PY/1Q!']J/=lO3S=mQ3HO4S=nO4S=o!#O/%!yb%3tO2S=p!s4$!$QP$=l!$~l%S=q!#]U~Q!$Sw,!#wdE!#vA';v!&1,PLS=r!tr&;!'-R'`!$J<%O!#]=6=sf0Q!$S|+>!#a#~!#a#O!$RxK!$-a0=!$Sm+F!vXRt!vX'r!y8%f1!y6,!vX7uf!$Ri-!vXP!#:?%!wf&Q7QQ=\!&N'$=v!$O0$=wO!%PW%Q=v!tV,O2eg03RkS=xQ=\Q=mO2eQ3Ep-0g03T6S=yQ!|E$Q=nO3S=zg03TSS={!|n-g03U]S=|!sO0}O4Q!sy&}O2!'@I0eQ=o!#<J$g03V:S=~!}d/!#IL$!sr$O2S>0Q=nQ4|Q>0O1S>1O3S>2O4S>3eS>4Q>3g03WIS>5p,2fxQ1Hg03X[S>6Q6AQ5hQ3EQ3H!s/N5PQ4|Q3EO!t8$7!#3m%>8!s,%9Q5hQ1>Q;4O1g03YlS>:Q6CO1S>;!sA-Q>:Q6GO1S><!s<3M!#7<%!s9-P!s95T!#7R%!s9%O1S>=!#7L+S>>Q;7Q=CQ>2p+02@!sd$!#9|~!#9|M>O!#9|0!s6-I!s6'!#?]B>?Q5i!#9}+>!#9}'>!#9}'>!#9}-!,4g$4S>@Q5kQ3!'Ch&?Q3=g03[7S>A!$rB&!$lc:!,5l10O1!s$=S>BO1S>CQ5hQ;4Q5o!#:g$!s4%!t63!,?f0!,7r7>DO1S>E!sg&:x!s~-gO1S>F!s7-hO1S>G!s7-iO1S>H!s7-jO1S>I!s7-kO1S>J!tm'_!s/'R!s/'W!u0-^!u>,_!si,5t!s=+5oQ5u!s40v!s40w!s40x!s4+:y!s~'!uD':z!s/'{!s/'|!s/'}!s/'~!s/&;0!s|,62!t2/63!s404!s405!s406!s407!zG%!|n$3!s$AS>K!s,%LO3S>M!sO?NQ4|g03\FS>OO1Q3dQ6OO1S>PQ!#@Z$!#W7'!#V~'!#Vm'!#V\'!#VK'!#V:'!#V%'!#Up'!#U_'!#UN'!#U='=AQ!#B`4;T!#B`<!sB8f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=85p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!y>962!s=93!s=94!s=95!s=96!s=97!s=%!#]I<!s$KS>Q!sA=R!tF$jQ=mQ4|Q=j!#>O$SQ4|!#@,%=jO2O1S>T!sF'Q5hQ;3!s%'4!#bt$>UQ7:O2S>VQ;4O2S>WQ;6Q!s4$!s/$UQ7:Q;6!sV%!#KZ$O4!%i]$6!us&!sYD3rO4!&$a$6P!sYKp!sY+M!sYKm!tg+G!sYKb!sY+C!%+Q$>W!#6m$S>X!s,%YO3S>ZO9S>[Q:XQ5OQ;3g03]RS>\Q4~!%>p$2S>]!t0$!s9+Q!sU$O4S>^!%VK$>]g03^aS>_Q1HQ!#D,%PQ>9Q>>g03_hS>`Q3;!#Ao$g03a:S>aQ1sQ>?O2Q>2O5S>!'-C+8Q>^O3dQ5Qg03aZS>cQ16!'DT$6f1O1Q!%2f%6f2O1f1f0!&nt,b8S>d!%F6$Q!s/$1O2O3S>e!#Ii$!sN%Q>d!&%W$!s/%!&76$!sx%3O1!sA$!$X3%S>fQ>e!sB&4O1!t$$!sB&g03bbf2!tO%f0n20!#H6&12!s-%0i2P2b!#^@$Pi2Q2b!&`\$Q!s+$HS>gQ!uR4>fpB112P!s+$Q!s+$HS>hf0Q1;Q3<Q2WQ3;O1S>i!%}E%3;!%Zo'>d!sK%!uO$Q1;Q>iO2O3d!&'E%CS>jf4f3!u&&L!'@d+1Sg03cFS>k!#YX%A!#YX~!#YXX?!s6,H!s62!%V<'!#YXP?!#FY'?!#FY'?!#FY-!$[X$!#uQ%>lg03dQS>mQ>[O1S>n!z7$1SQ3DQ2@Q3EQ!,S#$3e[S>og03fiQ;7g03h7O2S>pQ>nO2O2Q3HO3S>!%i:$<Q2R!&0z%>r!%DP%C!s5%sO3S>!'Z:-0!wm%i@S>u!#Nq%@Q>lQ>[O4!'Hf4A!#HV%@!'e@$>v!sC'f0!%<&%!uG$jJS>w!uG&xO2O1g03kRS>yQ>l!se$g03l_S>z!sJ&{O3!sw$!+lL&!{0$2!'f~-1SQ!y]+B!y]~!y]Z@!y]2@!y]2@!y]T@!y]+@!y]+@!y]/@!y]0|Q!yP0!xw+!xn+D!xn%}O3S>~!xn2Q!xi+AQ>|!xi:B!xi&A!xi%?0!xi5|Q!x\%Q>yQ>|!sv&!xJ9!'OnI!+|G%2!+|G$S?1!'Oq$?!#yv$!'M:_B!'M:/BO!'lH,BO!$+Q,O2S?3!'g-%?3O2S?4!'P9,?3Q?!+1x$!'P:?F!wD$?5O3S?6!wD/O2S?7!v5+!+Gm0!{]2D!{]~!{]ZB!{]2B!{]2B!#UpE?8!{`2B!{`+B!{`+BO1Q<SO4S?9!{W%?:!{W=!w,%;!{K<CQ?:!{K/?1!{14?:!{1-?:!s\%!{14!we0E!we~!weZC!we2C!we2C!#4DSC!wb+C!wb+C!#4D-C!#4D-?<Q>n!$^N$!wk1!{~+G!{~%=O3S?>!ww<DQ?<!#4D9E!#3#%D!#3#%?!x9+1!x9'<!x9/!sS&!x92!#4<I!,':%2!,':$S?@!#4<%A!#4<dF!#4</F!#4<-F!#4<'F!#4<$B!#4<&BO2S?C!#4<-BQ?C!#4<D!%B7$?DO!']S2?E!#499!{L+G!{L~!{LZE!{L2E!{L2E!{LTE!{L+E!{L+E!{L/E!{L%S?F!{O&GQ>nf3!{O52Rf6!w3%HQ?DO3S?I!{L<G!w%&H!w%~!w%ZF!w%2F!w%2F!w%TF!w%+F!w%+F!w%/FO1O1S?JO4S?K!w+&L!#7\/@!~I+4!~I'L!~I/!u0$G!~I4!wh57!wh%M!|+&K!s5%NO3S?O!wt<H!wt&I!wt~!wtZG!wt2G!wt2G!wtTG!wt+G!wt+G!wt/G!#8E/P!#7S9I!#6>%H!#6>%Q!x0+5!x0'P!x0/P!sS%!x00!#7QI!,6<%2!,6<$S?R!#7Q%S!#7QdJ!#7Q/J!#7Q-J!#7Q'J!#7Q$T!#7Q&TO2S?U!#7Q-TQ?U!#7QDN!zK%V!#7Q4W!#7Q9!{C29!sg%X!sv&M!s5%YO3S?Z!{C<K!{C&L!{C~!{CZJ!{C2J!{C2J!{CTJ!{C+J!{C+J!{C/J!{C0[!#43/R!{%+8!{%'[!{%/[!vm%!{%1!w1/L!w1&M!w1~!w1ZK!w12K!w12K!w1TK!w1+K!w1+K!w1/K!w10\!#3N9M!~;&L!~;&]!wK+9!wK'\!wK/\!sS%!wK-!#3LI!,>%%2!,>%$S?^!#3L%!'wIeN!#3L/N!#3L-N!#3L'N!#3L$`!#3L&`O2S?a!#3L-`Q?a!#3LD!,>~7S?b!#Ct:!z['N!z[&O!z[~!z[ZM!z[2M!z[2M!z[TM!z[+M!z[+M!z[/M!z[0c!~f0^!zA+<!zA&!vX%P!vX~!vXZN!vX2N!vX2N!vXTN!vX+N!vX+N!vX/N!vX0d!}R/d!yv%!}R0!}=3Q!}=&P!}=&e!w3+=Q2WQ>BO1S?f!sH,O3S?g!&g~'!wh&!s[2!wh+Q!wh~!whZO!wh2O!wh2O!whTO!wh+O!wh+O!wh/O!wh0hQ>C!wh+h!vw%4|Q>OO1!wm>R!wm&Q!wm&i!w8+>Q!we%!s@%!#47&ef0O1S?jQ?gQ>gQ!#nM&!-@5$>B!-?P$?kQ?!'Z^&>B!#nS1?k!#nS'?f!#nS0?l!#A:&!su,g03mhS?m!s7%O2dO3S?nQ?fO3S?oQ3uQ1<Q?fQ1<!uS5!,Kc%2!,Kc$S?p!uS+@f0!s?,O!&rD$Df1Q?kf0O6S?q!ss5S!ss&R!ss&r!ss+?Q?k!s@,O3S?sg03nKS?t!#CW%@!-F@,3O1Q2UQ?m!s7-!uM$Q3DeS?uO2S?v!{T0T!{T~!{TZR!{T2R!{T2R!{TTR!{T+R!{T+R!{T/R!{T0wg03niS?xQ>NQ?uO2!{a$2WQ>DO1S?yf<Q?uO1S?z!zF$<Q?yO2S?{!,Ng%<Q?vQ?yO3S?|Q!wm+A!-L,,iO1S?}!wp,?}!wk-~O2S@0!wk0U!wk~!wkZS!wk2S!wk2S!wkTS!wk+S!wk+S!wk/S!wk/@1Q!wf&~!wf,1`!&Mw+!sk$!ti'O!'[U+O2O1S@2f=Q?~O1S@3!x2&@2O2S@4!x2+@0Q@2O3S@5!x2,B!x2-aO1S@6!x2,@6!x2,@7O2S@8!x20V!x2~!x2ZT!x22T!x22T!x2TT!x2+T!x2+T!x2/T!x209!x2&@7!x2-^O1f>Q@7O1S@!'~2$<!s>'O2S@;!wh,8!s>+3S@<!wm,C!wm-YO1S@=!wm-=!wm->O2S@?!wm0W!wm~!wmZU!wm2U!wm2U!wmTU!wm+U!wm+U!wm/U!wm0@!wm'>!wm,!&Wu1U!||+U!|q$!|s$Af?Q@>O1S@B!|s'AO2!x-,?Q@AO3!w~,D!w~&2T!wv,2T!wv-CO2S@D!wv0X!wv~!wvZV!wv2V!wv2V!wvTV!wv+V!wv+V!wv/V!wv0E!wv'C!wv<V!wv+V!wv,Ff@Q@CO1S@G!wv'F!wv/DQ@F!wv/E!|v-^O1S@H!|v-H!w~-IO2S@J!w~0Y!w~~!w~ZW!w~2W!w~2W!w~TW!w~+W!w~+W!w~/W!w~0K!w~'I!#:q/!tL,!tf+!wv%LfAQ@IO1S@M!wv'LO2S@N!wy,JQ@LO3S@Og0403S@PfF!wD$p!|I$!+h[1XO!#Vf&X!#6j$QO2S@R!tB$!yA$p+02U!#G=%!#VG$!-]l%1<!t?%f0Q2]!#Fq&S@Sp+01lQ2RfF!sN$f>Q2XQ5O!$44$!s2$hQ3D!#F?3O3S@T!sB'V!sK0!yz$O3S@U!s=0?}!s=&!sT26!s=&W!s=1=!s=&XQ4|Q3DO1S@!'_Z$@Z!x9'S@[!wL$2O6S@\!uk3`!uk2e!uk,]p+01h!uk&`!uk%`!uk-`Q!t$/^!t$'!}Y4X!x_+!wT&_O2S@`O1S@a!tJ0W!x63Y!x6+!%bh$@bO2O1!tp,cg041OS@d!{r$!tJ%WQ@`Q@R!';c&<!$?o&WO2S@e!%C6M!&cXA!$e+>:BQ5MQ:@O!%Pr%!%7~K!tI,!#Os$2DQ7\Q5TO2Q:CO!+^19!vI$_!vI+_O!+^1YO8S@f!x]&VO2f1O6!xB,@!s}$!ws0@b!wR,Q!wJ3_Q@QQ!w6P!w33!'wl-!w3?9yQ5MQ9w!w3NS@g!w,01`f0f!yw$hQ9|!w-1S@i!w'9O!%|VMO8!vv%@UO2f0O6S@jf5!v{,1`Q@_!#IO,S@k!w44!/?7,Q!{n1!wB4k!sS1QO2Q!{`~!{`0!&||$!'Mn'9w!$q8'!{k]1`Q@h!&0=$`f2Q9|!#fp%!{q5!uj+!wu73!wuVVO2f4O6S@lf3!wu&@aQ@cQ!|7'@XO2f2!+H3I!v|H!%n39L!%E+B!$rE@IQ!&p8/@!'iFC!$vfF!%re&S@!%[jBJ!sV$!&w<'@o!+tC$!y&W1bQ5U!&vJ$@pQ1TQ5W!'DC$@qQ!$rt'5[O2S@r!sE$[!sS$!$t3,!%Fg7f0!#6=,!yU,!#6G'fXp+02C!&p8N!}$~!}$-!|z%9y!'@[3HO3S@sQ9yO3S@t!$w|$@s!}D^!$vN$@hQ2DQ5YQ@hO2S@uO2Q5Y!%+z%!}F4!#F,'!vz6!}GPA!#u-EfHQ?nQ1<eS@vp+02[Q3=O!-~e43?!#IS&;Q3?!#dZ$@wQ1<ef!-~8%@xO3S@y!#uadZ!#ua/Z!#ua-Z!v3+Z!#8@$z!#A3%@zO2S@{!#ua,@zQ@{!#ua+!#f{%R!uG&!/3X%!#dY&W!uG$O!/#G%@|!#v54f!-@<5S@}O2S@~!#v56!w@GI!#f[%\!w9&AO3SA0!v_e[!v_0[!v_/[!v_+[!v_$A!/A`$fQA!s4$2!v_-A1QA2O!#yB?fK!#y?7A3!v05!#|PI!,}X%2!,}X,SA4!v1e\!v10\!v1/\!v1+\!v1%!,?g&A5O2SA6!v1/5QA6O!#|MC!,~R7SA!$NV=!y:=K!y:&^!v//8!v/e]!v/0]!v//]!v/+]!v/%9!v/'9O2SA:!v//9QA:!y:B!$3%$A;!v/5<!v//!uz>L!uz&_!#4I02Q!/3=+A=O3SA>!v6e^!v60^!v6/^!v6+!#bj$A?!v6'?O2SA@!v6/?QA@!#4'52!/45,AA!vK02Rf4!vH%BQ2Rf!-Gb7SAC!vQ,!|`J!-#C%2!-#C,SAD!vGe`!vG0`!vG/`!vG+`!vG%E!vG'EO2SAF!vG/EQAF!vG%SAG!|c?!-$@7SAH!|c;!y^6N!y^&a!y^14!y^/IO3SAJQ1SQ!t]%!wc,!x%/K!tr0?HQ2RfP!x+%L!tr5MO!$DW&!t]0O!t]&b!t]15Q3@f1!t]&NO3SAO!wtZ1!wt,a!wt0a!wt/a!wt+a!wt%P!wt'PO2SAQ!wt/PQAQ!{=65!v:/R!v:1MQ2RfQ!x'9S!$B^K!-$0%2!-$0,SAT!{+ed!v60d!v6/d!v6+!$sf$AU!v6'UO2SAV!v6/UQAVO2O2SAW!#8i@!-%,7SAX!{+:!yG1Q!yG&d!yG17Q3@f!$&e$SAYO3SAZ!v7Z4Q!u6'!xI+8!xI/[!#4`2:!{Z%\Q2RfT!s2%]!uT5^O!$e6Z5!wp,e!wp0e!wp/e!wp+!+]Z$A_!wp'_O2SA`!wp/_QA`!{$69!u]/a!u]3;!uQ%bQ2RfU!x09c!{/Jj!{/&!/'$,SAd!{/eh!v=0h!v=/h!v=+h!v=%e!v='eO2SAf!v=/eQAf!#@oD!/+$7SAg!#72:!uPU7!uP,g!uP0g!uP/g!uP+g!uP%h!uP'hO2SAi!uP/hQAi!xg6<!xg/j!xg3>!xg%kQ2RfX!s2%l!un5m!sx0=!sx/n!sx3?!sl%oQ2RfY!ve5SAp!y_Jn!y_&!/+S,SAq!y_el!w50l!w5/l!w5+l!w5%r!w5'rO2SAs!w5/rQAs!y_D30!y_9t!y_:!vd,!w&/u!w&3B!w&%vQ!/NS+!v|'wg041lSAx!w%F31!w%%30!w%/!#R?eo!w%0!,lU-2!,lU'2!,lU$A!#R?&AzO2SA!#R?-AzQA{!w%E3!w%9|!w%5fAQAx!v,>!,~%%2o!#9u0B!#Au-}O3SA~!vAe!,{I/2!,~+-2!,~+'2!,z~$B0!vA&B0O2SB!,G_-B0QB1!~S6B!yU-B2!yU3!$zy$B3!v_&!,zS7SB4!v_,f=Q:Z!}X5o!vN&n!v:%B!vQ,AQ3@f=!s=&6O3SB!,xjZ=!vQ,m!vQ0m!vQ/m!vQ+m!vQ%8!vQ'8O2SB9!vQ/8QB9!#H_%B:!vT0A!vT/;!vT3!%+?$B<!vT&1!#525B=O2SB>O2g042FSB?Q1HQ!v5-[!#@n%!vO%QB6fKf9O6SB@Q:ZQB:QB>f5!s1$;QB=f1!tQ&!#wB&f]f1O!#w>0!x/&2!tY%012DfUf1g043SSBAf1Q@[Q3GQ5Qf0!uw$B<!%3=%2SBBO6i2R2Hr!s_$!/ZQ$0O4SBC!%kw&i2S4Hfr!xt%Si2T2B!s2%!&7t%!%6''1012!s/$0!$Jc$Ci2U4HRI!sT%U!sT'11!sT;V4Hms!sT%V!sTEW2m!sR%W!tV+!sR-123!sR-X2R!sR%X!sR=i2Y1epB212Yi2Z2A!'i=$Zi2[2A!&,x$[i2\3A1!#r:$\i2]3A1!+8n$]i2^3A1!'fO$^i2_2A!s?%_i2`3Hms!s3$`!s+$Ci2a4__rc!s4$!,gm$`i2b4Hinv!s4$b!usEc3Hf!wy%c!sSEd2H!xG%d!sRC!s+$2!vn?!v=%e4Hsok!s4$ei2f3Hfb!s3$fi2g3Hv!s3%gi2h5Hpin!ut%hi2i4Hsc!sk%ii2j3Hs!u{%j!#>LI<!#3r%;!#3[%D!#:L$BE!#71d:!#3^/:O1Q4eQ4!#Dd-!s6$!#DdD>!~q%SBF!#6J2G!#>-6eQ3{Q4^O1g044dSBHQ4^!#s7~!#s7H!#rbD!#r5E5?Q!+\o,!#r2Z@pQ!#qt$@rQ1bQ5[!+[[%!v|+!w&'!#qi8!'nG/!#qi,8!&Ht$!#qiMO2O6!,_]&_Q3|Q4^!,_]1BIf0!'cA&i2k2I!%DQ$k!,dD&3|Q4WO2Q4ZQ4\Q!,v^'4`Q!,vH'3|Q!,u`%4!+L3H!xl3!'tZO5>Q!,l:-!we;!tj,3|O3!'te&!vRG!#3\$!uv$!,g1n!zs:o!#{N`>!#zW/!%oJI>!,hG/!#zW[T!#zW&!y>&5XO2SBJ!w@,5[!#?M,!{Y8Q5\!w_W!,hL;!sO$!,hF03|Q!,h%,3|Q!,e1'3|!s+$!,e1t!,de'3|O2SBKO2!,dhA!'~c,!,]G&!'jZ+!'jl'!'j~'!'k8'SQ!'k\2!'kn'!'l$'\!s/'!,Z\$VQ6`Q6aO4SBLQ!,Ym+BMO3SBNO3SBOO3SBPO3SBQO3SBRO3SBSO3SBTO3SBUO3SBVQ!,AX1BU!,AX7!,A?07ZQ7]Q!,>317aQ7cQ!,<LW!&I_+!&LJ%p!s/'k!}@'O3!&zM3!&Vd,2O!'0lDz!&R4\!%y_FH!,8B+!'Dm6!~qW!$-J$H!~q3!,7`$!'0dUBW!w2081!'=<$!,72$T!+Jr%!|=$TQ1^Q!+J{$bQ9]!+JoL!&t,&BXf!'8^'!$J5&!#;E'p!'11'!':2%!&SPM!s+$!+JZ285eQ!,6;2BTQ!,1+1BS!,1+Z8?Q8@Q!,/,88GQ8LQ!,%}=!+jRI!+~u,!+ieb!#9A$@!s|$dQ8b!+G^+BY!y\+!+w+P!s+$!+g~<!-$K$5VQ8rO2O2Q!+uqu!'}g$fp!+gQl8zeQ!+tX2BR!+tXZ8|Q8}Q!+rw892Q94Q!+pfd!+oym!y:19:!y:-Z!y:+!+n:o!y:+9!+|E$B[Q!+mku!y=u9BeQ!+lR2BQQ!+g[1BP!+g[W9GQ9HQ!+e}79LQ9NQ!+cra!s%%!'8449PO3SB\!+cmM!#<a/2Q8\!'6X0!s201!'7D9<G!s1+53!'7>0SB]O!'7Ec!{;-9T!#=/%8gQ8aO3SB^!$I#+!#=+^!+dt$B^!srJ!#?;:UQ9xO7SB_!|{,Y!'3}X!s+$O!},:sQBJ!'2|$5Z!#=r,f6O2f7!s7&b!+bK%!&:<%!,l|$Wf4O2SB`O!'fC'BaQ!,/B-!#>P,SBb!#>YE!'3r5f0Q!+bA/!#8Y,H!~B5!|T+:f>!'3?':O:!~>c`eQ!+aA2BO!&k_V!&u^3!-D-$!{q03Q8!{O$SBc!{R`!zE%!+x#'SBd!zH]8jO7SB!&rv+!+_Dpf3!+_@$!yS$f5O2SBfQ!+^xQ!'#5'?O!+hi%Bg!s8/!#YY'!#Ym+!yD+<p+01`!+_2O9leQ!+^V2BNQ!+Y>1B!'9hJ!&qw;<E!&qi2Bh!yY+!y7iw!#4VI!xm/!+Uz]!s+$!+Ur8f3Q9|O2QBfQ!+U$Z!xc0!$Xa1!+U$0!xc%p!+U$S:0eQ!+TZ/!#Sb+Q:7Q!+QJ'!+Q%%TQ3|!&\I'!-,@H!+J9c!#;IE!$ev+!#\5J!+IU-!#\3[3|Q:C!#\3':FO2!#[t;!+NMU!+NBW!#ACG!'RQ+oO3!'RCH!'-P28\!#@]0!+~7;<G!sO1!#A%D!#8$D!#?',!sH:!+Of,!#8lP!yN@!+[s$!+r<+!$ZlFc!#Xu?!+P8$!#A<u1bf4!#9}'<Of6!#@}'4f3!$[/%!#AC+!sD,6Q!+|Q1!#Xi$2D!sa%4O2SBiQ1`f5f6O2SBjO2SBk!#Y-$Bk!#Y->!#AYY!#5L1!+Qt:!#AW'1e!#A\Y!+Q~-!~-%8O2eQ1TQ:NQ:M!+Qh4BLO4eQ!+QX:Q!+QS9BVO3O4SBleQBlQ!+QN$!+Q>'BLQ:WO3SBm!+Or5BmO4SBneQBnQ!+>O';=Q;gQ!++=-!'{5-!'rS-!'mr-!'fQ-!'`X-!'Pt-!'I9-!'@m-!';B7!'7hU!'7M,!'7'D!#Zf,!'5tf!#TI'<i!{N$!'5Cef;!'5@~!'5@I!'4oO!#XF,!'3ylB[Q!'3Iu!v{%!'3Fr!'&9%Q!&}{%!&ji$>4Q>3Q!&_>+Q!&_9[3HQ!&_9'!%'F%Bo!s,%pQ!&]b3!&[C$!&Zi5Q>AQ!&Yk9!&Y34!&Y''!&X{'!&Xs'!&Xk'!&Xc+a!s/'!&XcBaQ!&UU?BqQ!%S@%Q>PQ>RQ>SQ!&J>,>ZO9SBrQBmQ5OQ!&FQ3!s@$O4SBs!&FQ&Q!&FL1!vN%!&E~/Bs!&E~$Q!&B7<Q>kQ>lQ>mQBrO1SBt!&>t7Q>oQ>pQBtO!&>`'BuQ!&>=3Q!&>80Br!%^U'!&=v7Q>w!tD&v!%Vb&!&=l%Q>z!s@&wO!&=gH>|Q!u20BuQ!&:<B!tm-!&9z8!te-!&9z%!t]:!#y[8!&9Rx?3Q3|!$1y,!s6$!t[$;Q!&8OD?:!vE4!&56B!vE/!&567!vE,!&56&!vE4!tL'<QBt!&1},BuQ!&1cB!tL/!&1I7!tL-!~l$D!tL3!wc:A!wce!&0y4?B!wc2B!#~b%x!wf%!&/|=?GQBt!&+h,BuQ!&+Q??L!v:0!&%:7!v:-L!s\%!v:3!t:,!&$o>?P!t:0!%}D7!t:-!%}D%!t:0!wL:!%|tw?T!wL2T!wL&y!wL%!%{w=BuQ!%{T??[!v$0!%xC7!v$-!%xC%!v$1!%xC0?\!sx0!%tp7!sx-!%tp%!sx-!vx:!%tHw?`!vx2`!vx&z!vx%!%sNE?c!uf0!%p=4?d!uf/!%m+%!uf/!%gN$?lQ?oQ?qQ?s!%K_%!%cg'?wQ?xQBq!%`Q+?yQ?zQ?{O6Q!%`%'!%_Q'!%\@$Bq!%\@+@2Q@3Q@4O6Q!%[L'!%Zt'!%Wc$Bq!%Wc3Q@:Q@;O6Q!%W9'!%Va'!%SP$Bq!%SP/3|O1SB{Q!%S''B{O2SB|!%S--B{!%N6'!%R^'!%OM$Bq!%OM+B{Q@GQ!s`/D!s`0!%N@&!%K/$Bq!%K/+@LQ@MQ@NO6Q@OQ!%JD13|p!%Ix1@\Q@^f1Q@jf5Q@lf3f2!$=hg!%6S]!%5{'B}!#rfG!,,{'!$>Y<!#U#'!{B%~!#L{%!#<U$!$>iN!$Fs~!#a'I@t!#a'P!%5t'>O3SC0!%5[/!#a9^@u!#Y4&Q5!#75%C1Q9]!#aD<!%5fBfX!,f5N!%5h:!%4ex@z!#5~0!s6$!#C'%!%3<N!%2rxA1!tl1!s6$O2SC!to%!%1{L!%1VxA5!tm25!tm&3!tm%!%0\I!%0:xA9!tk29!tk&4!tk%!%/@<!%-bxA?!t^2?!t^&5!t^%!%,MC!%,$xAE!te2E!te&6O2O;SC7Q!%+-A!%'P$C7Q!%&b+!%&+xAP!tx2P!tx&8!v_%!%$x;!%$SxAU!t]2!%I2%C9O2SC:O;Q!%#Y;!$~{]!t#%!$~+yA_!uI2_!#5c+!$|l:!$|GxAe!tX2e!v{&;!t[%!${M~!${M-Ah!tV2h!tV&<!tV%m!uy$nQ!$yI:!$x|xAr!td2r!wn-!$x#:AuQAwQ!$w<7!$voxA!#<I1!s6$O2SC=!tw%!$uuD!$u<xB0!tf1!s6$!v\&!$sy4!$s=xB8!tR28!tR+SC>QB>O2Q!$qI$!s4$f5Q!$oy+!tl$S!s+$!$okC!s+$U!$k?GV!sLH!$oUC!s+$X!$l3B!s+$Z!s+$[!s+$!$\+$]!s+$^!s+$_!s+$!$nt%!s+$!$nl%!s+$b!t|Hc!sLH!$nWi!s+$!$qz$!/OR$g!s+$!/L<$i!s+$!$n%9!$mY{!yz04!#6B&?!{Q%!$m$<3|O1QBHQ3|!#PB~!#OmE!$l30!#Om>B~Q!/Rc%>O!#ObQO2O6Q!$j\-!v&$k!$b}Ki2l2C!$k3$l!/PQ'K!#~2%2O1O!/s6+23!$~q$4L!wQ&@O!/s$/!sF$!s;$1TQC@!s;,O!/s$+!sJ+O!/s$,4!s~&N!#3M%Q!/rr15O1Q4F!s~%!/nZ0!zP9!/i~^!/rP2!/j-4!tM%9!/pZ=!/j=$CA!$'0$Q4Q!uN$!sC1BO2QCAQCB!$oo1CCO!/pb'C!se$2LQCDO1QC!#H2$+029!/x}3!/i|?!tE$6!w&&V!x&&EO!/op'`Q4X!tp/!/ib$CF!uJ0!s;&G!xa+CFQ!s4$1TQCGQCF!xS%!s<&O!/ox'`Q4]!t'/!-HA$!t$/!,gK%!xc,CBQCA!t$&AQ!vH$!xU8!${&3?!#wP%>!${&$CH!${&$CI!#4Od=!xu0=!xu+=!xu>=!vQ%J!u~&!%0;'=!#Vg'!sH$!v</!sY&KO2QCJQCK!y33L!y3-M!y3'MO1QCL!#>B%!$|M=Af!t'$N!%3q3CO!yT>DQC?!tl&!/lq$CP!u\0!s;&Q!yf,!s@'!,>/$CRQ2DQBK!s;1SO2SCT!x_'RQCS!x_&SQCR!ya&!s<%SCUO3SCV!v|3<!so%W!v|3<!v|+<!v|3!sY&XO2SCY!z--JQCKO2SCZ!tP$KQCJO2SC[!$qp%!t-2!$C1/!t-1!,k6$C\Q!/p|&!t~/!sC&]QC\!xD3^!/q6&!sV/>!sV%_!tN3>!tN+>!tN3!sY&`O2SCa!#aKP!#aN6!$>p,8\!/&>-!-1]&C!-1]o<JO3SCc!%p0$CdQ5?!sH&C0!s:&e!$XQfCeQ5?QCd!#c6OCeQ5M!s[,!$=zV!w20!,yc&f2O2SCf!xR&@!#N^&g!s>%hO2!}9'1f3!#65$B`f!#vQ$!z[/5!/zc$SCif4O2SCj!s>$eQ1Wf5O2f4!%;o/!#d47!$2+$f!-y[4!''S/!zA&F!/io%6!#@5L!#Ea$!#?G&C`QC_O2SCk!#i1l!x,F!yV+!#h,U!w5%ChQCh!vj$!#gl4!vN@O3!vJW!%#GNCS!#9|%CU!#69$!#3l2l!%#d'CXQ1!/hg?>v!#<$%m!#<$d?!#<$/?O!-R0,!/hW0SCn!#:p&!0Gz%!#:o<>s!#:c4o!#:c6!s-$4SCp!$RY%!uq>!uc~2?O1!/h]+Cq!u^'qO1SCrQC\!ub&!u:?!$U+&!$F5&=Q=eO3SCs!%'3Q!/]u$!/_~$RO4SCtQ!%&x/!/`@'R!,r>$CuO4SCvQ!%'i2!%'N']Q2M!sW$C!-<l$CwO2SCx!/`,$Cy!sV1Yg046>g047LSCz!$:9'6TO2QCzQCxQ;!x;${O2SC|!/`-,C}!u71!tG/^!t{$CO2!u$&~O2SD0!sG'!/`E$CO2SD1O2SD2O4SD3!%,K,D4O3SD5O3SD6O3SD7O3SD8O3SD9O3SD:O3SD;O3SD<O3SD=!$p9+=!/`5/<!x\+<O1fF!$vb&!sB+1!/`50=!/`5S!-l9'!sf$CO!-XpOQ!/^X'<O!-X1$Q!/^0'<O!-Xl3!#Ag-D>!#Je+!sc'SD?!#fD$!sC4{O2SD@O2Q6}QD>QD?!s+$@Q6~!s/$>!-Xi%D>O!-l,D!vv5!-l,&!tm,!-Xl/!$suRQ7IQ!/Sa,E!+R?%O!&>BM!s+$!-O6M>Q!&>4$=v!/Og-!-O68=\!/OV'!v7$!/OP0=Q=e!/OP%DA!~}&CsQ6HQD<!zc0!%4v,D!%4vyQBWQ!%/]C9!t^$!%/]i!w%Jm!w%FG!w%BH!w%$B!w%-KQD;!vAH89Q!/<j7CO1fD!#>SN!{y$Q!t]$CO2SDC!s4'GO2!u%6K!u%$D!u%-NQD:!y+0!%2a,<!#@9'<O1fC!%2a/!#4i0!sc%!-f]/DE!#4lPHp!#4lTSDF!/<g+<!-y?&DG!%4B+<O!/<I9!#4r%HQ!,hz'!sf,IO2SDJQ1SQ!sF4JO2SDKO2SDLQ6}QDHQDI!s+$KQ6~!s/$H!#4x&HO!/<'I!w,0Q!/<'-!#4x$!-z#/D!$qW<!%0?I!%6V0!%%F4<H!$fL-SDN!%%=7!$x['!%%f0!%%$$SDO!#Oif!%$z$b!$2+$DPQ9SO3!#Of+8d!s7$SDQ!$6B&DR!#OiB!+l5D!/3V[9xQ8lO7SDS!sg+8oO8SDTO8O8SDU!$f~u!#ON%8!#v%$SDVf4!#Ou$5!s0$SDWO2Q8sQ!/1P$8Q8uO2SDXQ!/14'DY!#Of1!#Ol=!s+$!$f@+1}!#;d+!#LI%!s0$G!s0'!$_#2E!%47&jp+01kp+029!%$wc!#8=I!/1>B=\!/1>4DZ!#6=3NO4SD[e!#6=,QQD9!#6=/!%;d,<O!#\a,!/}7+!sB+1!/1>0!#6=1\!#6=P!si$!#6=S]!/1>+!#5U+^!%=E+!#6=6!#_'+SD_Q!,w\'!sf,`O2SDaQ1SQ!sF4JO2SDbO2SDcQ6}QD_QD`!s+$bQ6~!s/$!/cZ&D!/cZE!w,6Q!/1>-!#6=6d!#6=e!%?Y,!#5?m9:!#5?%e!#5?'!#51,!+yvD!/0_C!+tZ,!#4C&g!#4C|9>!#4C%hf4O2QDWO2SDiQ7LQ9@Q!#3~k!#3`&!#3~8!#4D&!#3~~!#3~?r!#3~E!//y2Dj!#3~3QO4SDk!#3~,CtQD8!$Hn~!$HnC9w!%T7/SDl!#daH9y!s^2m!zAOSDn!z%-TQ9|!&a`$TQ5Tf3O2SDo!yc;SD!#S'/!#EG+!#6:+f@!//qPT!#H;&RO2QDC!#H>4CtO4eSDq!x#-vQD7!$Mo~!$MoD!/4z,9DQ5>!%D15!sfK5I!#4a%r!$Mz`!/5,$Q9E!#~$&1bf1QCiO!$Mu>!x/6!#M\,!/5+S!#MQ'Cu!#MQ6Cv!x9$s!#>:,UQD6!#>:/!%LO9A!%LO~!%LO%Q!#7,2!%223!/Z>%jO2SDtQB\!,]ON!%2>2<FO4f6!#Io,6!sI2!s6'53!sM/O!%2c66!t286!,^$%6O2!t,-8\!su3O4!#<nkB^!{3$!#K+19T!s7$!#siI!/Y#~!/Y#%rO2SDu!#nq'!s^?DuQ7CQ!/YT'!u5-!%Mn`i2m4__x6!s4$mQ!z95!#>C'5Z!#>C%vf5!#K`'!,H>$<OQ9@Q!%M<Ym!#`&-!#=~+!#>NA!%MC+!#>M0>!#>M~>Q2WQ=w!#\\C!/0o2Dw!#>E3UO4SDx!#>E-yQD5Q:2!#mO$p!#Jv&!u]&O2SDyQ2NQ:6O3SDz!#I:+6qQ!s@$O2SD!,0,%D{!-mz&D|!#4^&!s{'=!s{2}!sD$T!vn,!%Ct'SD~!#4h;:;!sx,A!sx1E!0:Z%E!,n`$^QE0!-m]1!s`+C!s`0!-mT6E2!#I58!#<62!/xFD!}b^G!#@n&E3!,yf1!#<JA7C!%Kf+!}VN!#HY-SQ7L!#AM%f1Q9E!#<4;!%PT/!|C$!wK$4!s8-!w1'!#iv$4!|5SSE5!z'$}!t%&6Q6v!s4%!y=<E1Q!x0;!#:s5iQ7n!#:h%SE7!sE&8U!#:t+SE8!#:y42!#]]23!/EF:O!#BKf!/Xf+E9!#8nY7DQ!/CR~?!zp/!uJC!#D%$G!-$r?!|I]9y!#:zG9yQ!-p`0O8SE;!#:rU!#Q{1bf0!%Fw'7Lf4O2Q!%`s$!#49$!%ah$bQ5Z!%xNL!%>_+E4!#:+5!||,fFp!%kn%2>!#ooTO3SE<!%Ev-!t/+D{O2SE=e!#Kx,TO2!#Fm&xO2O2SE>!#Fp3yO4SE?!#9e-}QD4QDzQ!#8q'!#8Y$!/'y&g048ZSE@!$@F+!/Ro0EA!'@{'1!&6h2EB!s\+f0!'`R+!sW<O!//>$O!$K&$4SECQ3uQ!+tT$3E!/,\+!t\'!s{,!tJ6D!u$-!#9_&>!#:A1E!tc,SEF!tfJDSEG!tf&3H!tf3!si'ED!s[4H!#5uL!$PxC!/5YV<;!/5=1!$Pu;!uD%!v+,!/3q,!&9MP212I!v=81^!v=+eSEIQ3v!z5$!wS,Jg0498SEKQ!%=I$EJQ3H!,y3$!w%+!#;K'SEL!s?/D}!$;:$3EQEF!s]$!sM'Mg049S!t92!#:UP!#3`+!%i|,!#?][7D!-9p^E:!#971!xmB!#70-SEO!&0&V!-9e27J!-FD%Q82!/T0$!wN,!/cH/!#@:7!s+$!%cz%E4!#6<5!#6:,6!z7SO4O6!z;8!~v%EJ!#3C=P!z]+SEQeQEAQ!zH,AQ5PO3SERQ1d!uO%Q1dQER!s2%g04:3!#5z0!#AMS!~\3!-PIO9W!xDH!#;i&9!-hc$^f1!#E%5!/HX5!,0uO!wO'SES!wR2EBQ!w'0TeQE6Q!#;2,!sS2!#7r'D{!#9?NSEUe!sq,!#;c%|!#;n'!/J5'!sR%V!#;u3}O4SEW!#;u,!$8\+!#Na&!$Yo$!#nt+Hp!#nd'!#N}'!$N:%SEX!#Ny&!#Nv/!s=$O2SE!0IU%E!0IU&Q!/A$'!#Ns'O2SEZ!%gAK;!tq3!#dT/!tq+C!tq-[!tJ$!#Nr&[!#Nr5!su-!#TN/!su+E!su-\!#B25Q!/AA0!yTB!vJ2!#C'$SE!&<c%E!&<c&!#R?,!to->!to+>!to-!$Rm+SE^Q!#DQ&!/@$'!sK%!$T4$E_!u7+0124!#x?&!sN-!$SQ$E`!sn%!tO&:<!sl/!t9&a!%pQE!/BC'!se%!+_K$Eb!uk&c!w^'bO!/B16!sZ%DO!#SL:d!y43!we&SEe!t#'\!x_AG!vn+G!vn-G!u[+!tE8fQ!#HZ+!#544!$Uqh!#ir$w!#i2$Eg!$U]$Eh!$ToU!#Lz%!#a`$!/P1$!s|&i!#ay+!sK%<J!-;k%H!0N\Q!#Kr,!$UD61`Q9!%=4$SEjf2O2SEkQCf!{X%!wX%!#p&$!w:&DQBi!$UB$!#Ku?!$Tc6!x?0!xS,f<!0UnZ!}[$`!ym&lQ6v!s4%!#;K<cQ!zV2EeQEf!#y}5!%~r,!#U?-DN!$\_2!#U\-!s+$!#hP&3!#i\$!&759O4SEm!zJaG!#pV,!$4X$a!-Eh&0O2O3SEn!yb&!-sE'Ep!#D+B!tAG!'U-'Eq!#D{Z3!-F:G!#W4\8!%v>N8!%v>@!#`T]!#>H$[!/[I$E!#u;&SEs!sdAEr!#WB1SEt!%wj|1QDvO2Q!/u<$9\!&9y05O2SEuQ1TQ1`f5!%w_;Bi!sP%!,rW%Ev!#7B%SEw!#Hd1!#klN!#b>/G!#b>%!#8k6!#ID2!2g0/f@fH!%lI'@!#kq[3O6Q6qQE!1WA%ExQ6v!s4%!#3uRQ!#:=;!#}1bHQ5?QE!0L<'Ey!|pC!$&T,!{M]Ei!t?+z!{?Bi!#_[3!#~0[2QEjO2SE{Q1TQ9Ef3O2SE|!zT,!#:Y%Wf4!#AJ'}O2SE~!z_$}!#_e8!#~d5!#:X?@fD!0iJ[3SF0O6i2n2H!#X7$n!s+$C!#Hd%!#BG1!$;7$F!#k&%F2!/Qv+=eQD0O2SF3!s4'2O2SF4!$#j4D3O4eQ!/Qq$CsO2SF5!&#?B!s^$!&#?'D=O3O4SF6eQF6Q!/Qg1>Q=\O3SF7!sV&D3!s/&!$^b'!$_\+!$`=&!$`O'CtQ:VO3SF8!%rP'F9O3SF:!&$40>Q=\QF:O4SF;eQF;Q!/P{1@!/P{$F<!/P{=@!/P{$F=!''Y$F>!sG6`O2SF?!/P{$F@!sG6gO2SFA!/P{$FB!sG6kO2SFC!/P{$FD!sG6pO2SFE!/P{$FF!sG6tO2SFG!/P{$FH!sG6wO2SFI!/P{$FJ!sG6|O2SFK!/P{$FL!sG53!y@$M!/P{$F!,u&%FOO2SFPO2SFQO2SFRO2SFSO2SFTO2SFUO2SFV!/P{$VQ:ZQF>QFVp!/Q1&F@QFUp!/Q1&FBQFTp!/Q1&FDQFSp!/Q1&FFQFRp!/Q1&FHQFQ!/Q1$FJQFP!/Q1$FLQFO!/Q1$!tm$ft!/P~CF!+UO0@!+/W%>?!+,;$>@!++d$FW!/N05F!+QI&FWQ!/N$4F?!sD-!/Mp3FA!sD,!/Mp4FC!sb-!/Mh3FE!sD-!/M`3FG!sD-!/MX3FI!sD-!/MP3FK!sD-!/M@3FM!sD,!/M3BFXeQFXeQ;2QFW!vx%;7O3SFYeSFZQF!&1A$=Q1SQ!/FL$!/F0$!/El$!/EP$!/E4$!/Do$!/D3$!/CO7!#Rk$F[!#>:+?!,Ri$2SF\O2SF]!s[1H!s[-^Q!$X~'?!/Be&F_O2SF`!s[1I!s[-aQ!$JD'!s[,bO2SFc!{y&dO2SFeO2SFfO2SF!~[$hO2SFiO2SFjO2SF!~N$lO2SF!sX$nQ!/CBN!-Mz'!,kd+!0uYP!t2HqQ!/=%1!t2PO4SFo!xS$@QF!&2g$!/=%JQ;xQ!/9N2A!uVu{Q!/6F2A!uWSp!uN$BQFlQ!/6FNQ;~Q!/4l6?!u[t!/'^'!/0K=:!tI%6!uqQq!uq$DQFkQ!/0K'!/,Cm!tc$>!tcSr!tc$FQFjQ!/,C'!/+4HQ<<Q!/#SC!$li$!tcSs!tc$HQFiQ!/#SW!-~x1!/L+sQ<BQ!-|/6!/HPRFt!u_$JQFhQ!-|/g!/=csQ<NQ!-o|6!,-4$Fu!-o|-?JO2QFu!-om+!3:D%!-om-bp+01dp!0][-2;!-omQFv!vT$NQFg!s/$!-omJQ<UQ!-mp7:!vTuWQ!-ja7:!y7Sw!uX$RQF!/Na$!-jaJQ<ZQ!-h-79!uau]Q!-dl79!uaSxQ:ZQF]QFe!s/$[QF\!{rQ!#@[&FO!-dl/F!#yp$g!upu`Q!-b63F!#jg,!tGWO4SF!#Hg$`QFd!s/$^QF_!t^IcQ!-_u,!%9=/p+01l!tVOSFz!tBG!#^/2!-_]9!#f=64!0Z]$!1&l-F{!s5/!#f{'8_f4!&mW&F|!#Z_B!$s&O<oO8SF}!&Lgj!#l_'<i!#X`$F~!%B^&5V!%B^%9\Q<r!#`6K!$d?/!%>b0!$q52F!&M9&k!#3p$!&M9P:ZQFc!&Q6%FaQF!#7O$!xrW!&Q90!$j^D!$ipD!-_&D!$w:,!-dn%G0!#fIsDiQ!-^w$7!-^w0!#eKV!xA0!x,'!}p-!$iZ2!xK+l!xK%9!xKP!-^~HQ<tQ>l!-[h$G1!#h7$G1!-Xz9>l!-[h$G!$`\$QG2!sO>;O2SG3!sO&3!sO><O2SG4!sO&4!sO>=O2SG5!sO&5!sO>>O2SG6!sO&6!sO>?O2SG7!sO&7!sO>@O2SG!0BW%G8!-[h9>l!-[h$G9!sO&9!-Zn9>l!-[h$G:!sO&:Q!-[h8>l!-[h$G;!sO&;!sx>OO2SG!4\b%G<!-[hEG=eQG=eQ=4Q>lQ=CO2SG>eQG>Q!-W]:AO!+a:&!s0$C!s0'!+a:'AO1O1SG?!-W]&G@!t^&@!-TY0GA!t+$!t2OG?!-WU/GB!t$&B!-VX0GC!t$X!-WU$GD!s{&D!s{2E!s{X!-WU$G!-ZY%GF!uz2G!#XV$GHO2SGIO2Q!-T2$!s~+f!-T9;!sI0SGJ!t/&J!-T@1GAeQ:ZQGCQGIQ!-V<%E!t'BU!sI1SG!-Z`%G!-Z`0eQGC!t'%EQGHQ!-WA-A!-WAD!t'+!0?q%GL!t'3E!t'%G!-WA+G?!v-=!sB%SG!-[_%GM!v#3G!-WA=Q!-W<'C!+l6~!+l6XAO!+l60!s6-I!s6'!+l6P!zo=O4SGN!#fG$GO!-W9&G!4Yn%GP!-W9BGO!-W9/GQ!s_&Q!-V]BGO!-W9&GR!sZ&R!sZG!-W9$G!-`1%GS!-W9;GTeQGTeQ=bQ>|Q=fO2SGUeSGVQGUQ:ZQ!-R\'BQGOQ=nO4SGW!#AN%=pQ!-QPHQ=rQ!-O21B!#KEs=tQ!-Ld1!t2P!-Ld4GO!-Ld$GX!-QX%!sD$`QGX!-La/Q=x!v9$!-L\+Q=zQ!-LD'!vV%!-L1%!s1%!-L13GW!}:%Q!-L+'!s\$>2O4SGYeSGZQGY!&kFC5PQ!-Jz%G[!&jj2DQ?8Q5iQ?9!&jj/C!&jj@!-EW/!4V],!4U53G\O1SG]Q!&k@^C!-C#&!&k@'CwQ!&k@7]Q2=QC~O2!sN'u!s/'!-C|&C{Q!-BF$O3SG^!~\;O3SG_Q!&klCG`QF:!&kl7!s@$O4SGaO!&kl9!wP%!-35,Q!-30$?8!-30&G!&l0-Ga!&l0G?<Q>mQG`O1SGc!&l0>Gc!zv$3HO3SGd!#q;%>rQ?=O3SGe!#Hr,!&eb5G`!&eb6!&g0'<Q>w!tR&fO2!&ej0>z!s@&g!&l>I!#9[$F!#9[~!#9[XD!#9[1D!#9[1D!#9[SD!#9['D!#9['D!#DW-D!+~k$SGh!#9g%iQ!xT0!x7/!#|G$H!'wW%Gj!x@<EQGi!x@/!%~,,F!~k&E!%~,$Gk!xZ4GiQ!xR,Gi!sv&g!&p'N!#FS$!%g;_!&kF4!#PB,DQBx!#\b-SGl!%gN&GmQ1`Q2LQGmO1QGl!t|$!&kd=!|u,L!w?=?DO3SGn!w6<G!sd$`!&kx6!|P+L!vt-!&kx&!vt4!tZ'PQGc!&pZ,!tZ+3JQ?NO3SGo!tZ<H!sd$`!&l@6!&ph'P!tZ/!&l@%!tZ2!xH:!&lBw!x8%J!xH&y!s6,O2SGp!xH+!%lp&GqO1QGp!xH'!&l`:!#3o'K!#3o~!#3oXI!#3o1I!#3o1I!#3oSI!#3o'I!#3o'I!#3o-I!,3\-GrQGc!&t?,!yw+?HQ?VO3SGs!yw<KQ?[!yw0R!&tM4[!yw/!&p7%!yw3!tH3!,vX&Of!xf$tO3SGu!tT<LQ?\!tT0]!&tg4\!tT/!&pk%!tT0!{K:!&pmw!xg%N!{K&z!s6,O2SGv!{K+w!{K'wO1QGv!{K'!&q3:!v`0!,qu&Q!v`%xO3SGy!v`<OQ?d!v`0^!&uG4d!v`/!&qe%!v`1!sx/PQ?h!sx0e!&uG4h!sx/!,[{%!sx-Q!%|O=?p!%|O$Gz!wfeR!wf0R!wf+!s0$!&2Z0!s9$I!s0&!&2Z0!s7$SG!+I6&SG|!x+'|O1QG!+I>D2V!wq%}O!%}02G~!#5,:!w4'R!#55%S!#55~!#55XQ!#551Q!#551Q!#55SQ!#55'Q!#55'Q!#55-Q!#55-H0!zE0p!&y~4w!zE/w!ve%!zE0!#An2U!#An%T!#An$H!'/T+=!,c=%!s@%O3SH2!,g|1!sS0!tO%@1!,dk,@1!sf%!,dkDV!tT&U!sH$!s|+!,dh&!s=%!yb'!,dh$H3QH2!&|@%3!,cB>X!t&&W!t&1!,c?%W!t%+!,c?0H!#E:5W!sp&V!sp1!,c<&V!vG+5!&}t2!&{E$G_!,_G/G\O1SH6Q!,_@'H6O2SH7!,_@-H6O3SH8!&~=3K!sv'!,[W0!ze%W!$4H,O2O1SH9Q!,[A'H9O2SH:!,[A-H9O3SH;!&~s2!}=%Z!}=~!}=ZX!}=2X!}=2X!}=TX!}=+X!}=+X!}=/X!}=0<!wD&!'&+M!vk%[!vk~!vkZY!vk2Y!vk2Y!vkTY!vk+Y!vk+Y!vk/Y!vk0=!vk'!',=,!$nU4!sq$!to'!#:G'Y!#:X,>!{Q%>!',r+H>!,Yw0H>!',o4!w^%\!w^~!w^ZZ!w^2Z!w^2Z!w^TZ!w^+Z!w^+Z!w^/Z!w^0?!w^'C!#3i0!w[-Z!w[+Z!w[-Z!w[+O1SH@Q!,YW'H@!,YW0H@O3g04:SSHAf!tg$\p!|3$2DQC!st'!,1p$HB!t$$p!'1_,!,QZ,!5'w%!,T1$oQ!,ZL$XO2f=!,T18!,Sv4!,Sh'!,SZ'!,SL'@!,Tg4KO!,Tg%HC!sB337!sB&!s[4Y!s?'!,T+$!s$1SHD!#S0$O6SHE!uS3`O2Q!,Sq$k!uS&`!uS%!,Sq0!sj/F!sj'!w{4[!w{+[!w{-[!w{+SHGO!,Jw22DQC3!sP&\!#9K&H!#;|&SHI!,J~2HGQHB!,JpJ!%$S4a!tr+a!tr-a!tr-J!3@x$HK!#id%HJO2Q4t!s4&!#3F4c!sx+c!sx-c!#3F1!$zu0HL!uJ$!s%$!&JLZEiQ5MQEh!$p$'!&JLZ!uF%!,LS%!u$$EkO!&J[>!uh0!u|,!#meN!s+$IO8SHM!z6&VO2SHNf0O6f4!yx1!y\'!%Au-HOO1SHP!yc2!,Q/-!yi0!yf,Q!yf4O!s]6!~y&R!y~KHKQHLQ@gQ@if0!ss3!xy$!v9%SHS!v<O!v9%@!v9$Tf3O6f2!v9,6qQHG!zj&UO1QH!+g$$sQHG!xJ'<Q2!%[Z$!|`+4QHMQHUQ6v!sc%!uTN!zoH!$6-8!$nwf!$nJH!+\=eE{Q!$n6$!$mq+!+\=I!|'?f\f`!1@7X!xs&XO2SHVf1!&DlI!wzd!$tHEC0!$s/&HW!xOD!,UJf!&Xi'SHX!sVACe!'Eu1!$tH_CgO2SHYQDoQ!#{K'CjO2SH!&eb$j!#?z$!y9P!#924!y9Y!x|W!%5`zDr!1`s$H[!%4\+Cc!1m+-!%5]ODQH[!%'N$C!%+-&!%59gC1f0!$GM$9]f!0,D$1!/O[%2DQCif1O2SH\O2QB`!xC-!%5,E!xC5!xa,fX!~^V@Q!&sZDfGQ!,Vq$!,LJ%@xO3SH]!#a%d!'C64!uC%!s0$DQC4!s6,O2SH^Q!'%>+!sO,H^!#`b+!,Ug7I!,#>7H_!#`\6!v+GH!,LT1AO3SH`!v+e!'D\4!u[%^!v+&5!s6,O2SHa!v+4^O1QH!-O|0@}O2SH!#hy5!u_Fp!'B_$<p!'Da$!ub,c!ube_!ub0_!ub+!s0$!#fk0!,nT1!#fk-!s7$SHd!#fk&He!v'%QHeO1QHdO!#fkCc!y29fO!#z9;!y-=J!,K|1!vJ$g!vJe!'H}4!ut%`!y-&6!s6,O2SHh!y-4`O1QHh!v'AfL!v$9i!v$/!us>K!,M:0A=O3SHj!use!'Ix4!uJ%a!us&8!s6,O2SHk!us4aO1QHk!us,!,T|1ABQ!,X@5Hl!um,!|8Je!|8&d!xl/!&jiec!uw0!#8?/!|83!#MC0!|80!s7$SHn!|8+o!|8'oO1QHn!|8Eg!y69p!|8;!y:6M!,M,0AIO3SH!'GB_!u='!ut'!u?/!,UR7O!u<9!+c7$!u#4!,W-&!,R'%ANO3SHs!u#Z!'R5,!'PV4!u9%d!{;&9!s6,O2SHt!{;4dO1QHt!ub-!,Tz3!,X,5HuO!#8EJi!{3&h!{3/v!{3e!'Mr4!uF%g!uo&<!s6,O2SHw!zm+x!zm'xO1QHw!zmEk!xW9y!zm:!xf1P!xf&g!xf&YO3SH!#{%Z4!zg$x!x',g!u92!,T\1!,TS$S!u69{!ze%!tUV!'UJ,!'Sp4!tg%h!wL&;!s6,O2SH|!z=4hO1QH|!u8-!,T70AbQ!,V\5H}!z;Jm!z;&l!z;/!'Okek!um0k!um+k!#6H4k!#6H'k!#6H2!s7$SI0!zY'I!,CE$LQI1O1QI0!zYEo!xI8I2!#6H:!ukU!'Wt,j!uk0j!uk+j!uk5j!uk+j!uk3!s7$SI3!xx4jO1QI3!xx-!,TH0!,T?$W!ug94!sW$!,T#0AoQ!,Tg2SI5!yO9!'WWx!uN%o!{q&=!s6,O2SI!,sj&SI7!xd'7O1QI!,sr&!'Wu6!'Yn&!u]0vQ2Rf[!v65SI8Q!,RRH4!,RR%3!|4-I9!v0d32!v0/32!v0'!s0%!yG0!s9%I!s0&!yG0!s7%SI!,t1&SI!&;R%QI;O1QI:!|4D36!yK9<!w#5!,RmB!4Hr%3!4Hr%A}O3SI=!vHe!4F\/3!4F\'!s0%!vH1!4I&'31!vH3!s7$SI>!vH+!4F>&I?O1QI>!vH,!,R_1!,RV'!4E_8I@!vH,!,RV832!v7&!,o&%IAQB6O3SIB!v:Z!'^'+30!v:00!v:+0!v:50!v:+0!v:3!s7$SI!/@8&SID!v:'DO1QI!/@@%SIE!v=$!,RH0!,R?'4!|t7FO2SIGO2Q!,R:$IA!#>:'Z!#>:$!v3&QB6fJf9O6SIHQ:ZQIEQIG!,R:'IF!,R:13KQ1!,R425!,R4/Tf1QBAf1QHD!,R/1QBBO!&K$$!,Qy+II!$fW&!s9$!'`~~!'`~~!'`~-!'`x~!'`x~!'`xm!#A$3@!+LI,O5SIJ!#7u%K!#;#d>!#;#/>!#;#'>O1QC!,q#&SIL!|g'L!s>$!#@SD!,f9$IM!#3~4N!#;I6eQ3{QCX!'b0$C!0m-N!#mrW!#mEf!#lpE!#rnh!#lf'HZQ1bQCj!#rnP!&aG1H!s0&f<f@!,P&YCYQCWQCX!&2W1IO!'dL6Q1TQCQQCPO2QCTQCVQ!'Uj'CZQ!'UT'C]Q!'TN%!'SYO!&Qz>!#mED5E!%op$IPQ5MQIP!$$XM!tN&!u3%2DQ5S!{W%QQIQ!{Z$!wU+f!'Ky-!#kq'O!';AO!'O;'!'O0R!&#Y~!,El,<JO3SIR!&af$!vq%SQ7C!vq-!|}B!tA@IP!sr$S!#qyO!xB&!s['!'VIdTQH\QIQ!#qb$!%:@$2!#q{$Dv!'M\$!x|-Y!%:f&1`Q<!+,Y$f3O!'UuL!}g%!%5D1!y\5!'Uu\!'RQORQ!'R4-WQ!'OM+WQ!'OMx!'Nz$CrQC]!#9b%!'NrE!'NbR!'NQ'!'N54!%m0'!'L~-!'NG$D0QD2O4SIT!$r7'3SIUO3SIVO3SIWO3SIXO3SIYO3SIZO3SI[O3SI\O3SI]O3SI^Q!'Dw1I]Q!'A-1I\Q!'?=1I[!'?=ZDEQDFQ!'=\8DJQDLQ!';Kg!&\y1DtQ8Z!&pc&E8O3SI_!%@uM!~;@!3I6$!2xC+I`!#3g_!,/,$!&]++Ia!su+DUO8SIb!&$vtTQ8r!&Ik$bf5Q5YO2SIc!1HP$!s+$Tf5!%G$%1Sf9!s6$!1?0'!sH%bf5!#>H/SId!#3d1!s;$e!#3s@!s+$!'9|aB!&ZG$!'+~-;!#4CN!&mW5DZeQ!'8h2IZ!'8hZD\QD]Q!'7/8DaQDcQ!'4vg!{h598!&yM3SIf!{mk!3>d$!{m-g!{mC!{@/gO8SIh!{@w9>f4O2SIiQI!&BS%f!zv-T!,%>$O2Q!zo9j!zo^H!zo@I!zo~DjeQ!'3Y2IYQ!'-j1IXQ!'%i1IW!'%i~!'%iO9ZQ9^!&el$!vq,!v],!t[+!&el_!vU3weQ!&wi2IV!&e&2D~QE5Q!&p<d!}]/!&p+'!}f/!,7U1!2s{'8SO3Q8T!$V;%!3_52!~-+!&A9b@!t=$dQ5D!$9,$!s7%Eo!3#~/Ik!#;3_En!t$$!,IK'Il!suC!&q[[!$AH@vQ!1sL/9xO7SI!#S}+!&n{$!&>av!#I5$Y!$<2&Dv!$<2$SInQ1TQ<!-Tn$Io!$Aq$!,QT$!$Ak$|f5O2f8!s7%!&?+,!'xQ$!#5&$!&?32B!1>0$QBj!&7H8!s+5!#5LF22!#=3-H!}c=!~$,f:!#5M%!%sk$>!#5HTO3SIp!&\S'E=eQE>eQ!&ox2IU!}t3!&nI-!&lm-EHQEIQEJQEKQELQEMQ!&gv[1!#<q97iQ9v!'7@<!}fE!|{E!|NE!{;-!|NQE:Q<M!#RO,!&hE$!{ydB!,MU:sQInQIoQ1SQ9g!&G^&9}f9O!&hj/<P!{+@!z~D!s+$!2|-+!{/W!{,`4O6Q!&hh&SO6Q!&do%!{B/UeQEVeQ!&cE/!#OW+Q:2QF1!&bm4F!~X$bQF!%Is&!&cn5=!u^+!+9L$!uM%!+9X+SIq!#:~>!&]y1A!#oh$r!%qw$!tT%Ir!&]v=!&c@%!&b555!vTB!u^-6qQ!tt$O2SIs!ui%Is!ui'!~U%!&`a%T!&aQ$Ea!tA+!&a?,!&au%TQE_f!&`kD!&KCC!#^&t!#\g$!#^04<J!&]p+!4,4-!#]0HEr!s|$!&^h,IR!sl$!'JZ-!#]DdIQ!z6&:K!#\n$!#PK%TQ2DQ:E!/20%Q2D!3>i%!$UY2!#]1;!z{$!&JU/!yr&!&Q\0!&^C\ExQF0O6Q!&^@]Q!#8b@!3|f'!#8b5!%v{-F{!&^]18^O4SIt!yllEo!yV/SIu!#BjCp!#D'f!'4J'Iv!t?D!&^R+!&ZS\!zZ6H\O2SIw!#BC$Dv!zX%<P!,m:$bf4!&Z9$!&YeT!#dk'!&RA1!z`7f@fDfH!%xHN!zf/!,Qs'!&RF'TQF2QEY!,Qy%F4QF3!&Qk4ITO4eQ!&Q`RI^O3O4SIxeQIx!&Q`%!&QP'ITQF9O3SIy!&Pk5IyO4SIzeQIzQ!&FV-FnQ!&A5-!&>h-!&<%-!&:P-!&8w-!&6J-!&3$-!&0Q-!&,z-!&',7!&%lY!%{u+!&$nD!#aQD!#Xb,F}O8SI{!&$nkTQ<i!{8,5Y!'sD%v!s6%;PO2SI|!{B5SI}!#B+E!&$zQCfG!&$|,!%{WP!&$|o!,dJ4<m!#^d5~!#^dM!#^7OG0O8SJ!&$~t!#^,$9@QDXQ!xD8J1!#GJL!&%'Z!xT&!&%,%:!xTP!&%,=!%{6&!%{'%!%lm$!%hEK!,T1%J2!%hEh!%goaD!sn'!%goHD1O2Q!%gK?J3Q!%gKCJ4QIy!%gK7!s@$O4SJ5O!%gK9!vV%!%g//J5!%g/MJ4O1SJ6!%g/>J!#Wc$3HO3SJ7Q!%fyBJ4!%fyD!tD%8!%GY'!%fy+!s@%9!%fyIGiQ!u20J7Q!%cNB!tm-!%c48!te,!%c4&!t]:!#zz8!%c4~!%c4%!+\N'!%c4$J!$Fh'J!$Fh&J;O1QJ!$Fh&!%c4G!vf4!%b~A!xU/!%b~7!xM-!#B>$!vf5!tL'PQJ6!%b~,J7Q!%bpB!tL/!%bp7!tL-!%bp%!tL2!x+:!%bp~!%bp$!x++!%bp$J<!x++=!x+'=O1QJ<!x+'!%bp=GrQJ6!%__,J7Q!%_QB!vX/!%_Q7!vX-!%_Q%!vX3!t:,!%_7A!t:/!%_77!t:-!%_7%!t:0!wj:!%_7~!%_7$!wj+!%_7$J!$M8'J!$M8&J?O1QJ!$M8&!%_7>J7Q!%^uB!vF/!%^u7!vF-!%^u%!vF1!%^u3!sx/!%^u7!sx-!%^u%!sx-!w>9!%^g~!%^g&f!s6,O2SJ!/Fm&SJA!w>'AO1QJ!/Fu&!%]mFH0!v+0!%Z\7!v+-!%Z\%!v+/!%XB-H4Q!%Vf:J3!%Vf+!%V^$H7O6Q!%VE:J3!%VE+!%V$$H:O6Q!%Ug4!%RV$J3!%RVN!%OE$J3!%OE2!#`}-!%O8%!%O#$JB!%O#+JB!%O#0JB!%O#4!%Kn$J3!/~?5!t+%!6S#$1SJC!%KP+JC!%KP0JCO3Q!%KK4!xt+!%?P$JDp!%KK1HEQ!%H8-!tE/!sY&EO!%Gr5!s~+!%Gr&JF!$Rz&SJG!%A22JEQJD!%GrM!tT/!$x`$JH!%?h$JI!#dJ%JH!%GT1!sZ/c!wU,!%G60JJ!#Jc%!$EgZEr!$EYc7\f1O2!$EV<c!$EV\!%Fj%JKQ!%F`1HPQ!%Eh7!%EPLJIQJJQ!%E,Q!%D{7JE!x9&LO1QJG!#hs%JE!vC'!%D{'!yi+4QJKQJLQ6v!sc%!u#N!#PG-E8!x]+!#b9D!#aYD!#`bO!#t$:!'=$G!$QS1!#aNaIwQ!2\M$2O2SJM!-Bl$5YO2SJ!3AW$!|`$2DQ1`f3f3!+v/$SJ!7v6%JO!$R58!#Sv=!#aa'!%:O9!#aa,Xf`fdO7SJP!uG$!%F@R!%F6M!y5~!y5m!$'_@B!$Ny/SJQ!#j-G>!ybrJMQ!yN29]!yH%RO2SJ!s>$JR!%F78!yK>Q!xqU!xfT!$W<[!%De&!$2g%8!$2V$3Q7CQ!4{I+!#8iL!$-^$0Q!$Qd$!%DW$5V!vL$!#8m-!#\v,!#;++!vCS!%Cp:!%CN~!%CN%!#>r'!%CN$JT!$y}3]O1QJT!#Eg%!%BxN!%BV~!%BV%!u4+!%BV$JU!u44^O1QJ!0wz&!%BKL!%A~~!%A~&f!s6,O2SJ!/^J&SJ!%^8%QJWO1QJV!u3'!%A/I!%@e~!%@e%!u1+!%@e$JX!w=4`O1QJX!u0'!%@7<!%?m~!%?m%!t{+!#F3%Y!t{4aO1QJY!t{'!%?EC!%>x~!%>x&f!#3U-SJZ!y2+[!y2'[O1QJZ!u''!%>%@!%=_`!tB'!tn'!tD,!%=1'!%<g~!%<g%!v1+!%<g$J\!x54dO1QJ!,,}&!%<?<!%;r~!%;r%!tz+!%;r$J]!x,+^!x,'^O1QJ!$`-&!%;A;!%:w`!t<'!th'!t>,!%:I~!%:I&!u{+!%:I$J_!ww4hO1QJ_!tb'!%9y9!%9T~!%9T&f!s6,O2SJ!$wa'Ja!wu'aO1QJ!$wa&!%8]~!%8]=f!s6,O2SJb!vn4jO1QJb!ts'!%7i&!%7I~!%7IA!u%+!%7I$Jc!vw+d!vw'!}k$!5zQ&!%7I>!%6{:!%6V~!%6V&f!s6,O2SJe!u=+f!u='fO1QJe!wA'!%5_D!%5:~!%5:&f!s6,O2SJg!u++h!u+'!}7$g!u+'!%4C3!%3s~!%3s&f!s6,O2SJ!/n+&SJj!ts'!{<$!/n4%SJkQIGO2Q!%2P$!s4$f5Q!%1Af0!%1A~!%1A~!%1A~!%1A~!%1AC!%0q~>O1QC!#:0&SJl!z''l!s>$!{x'!%0==W!%0=%W!%#:S!#Wy~!#WyY!#WLE!#^0v!#WL'JSQ1bQJR!#]\\!+pS1L!s0'!#]\+8f@fD!-coO2O6Q!%0f8!,n4Io2C!yL%o!%1C'E!tj&6O1O2!$R}%!$@q'8!&>5%9!&>5~!&>5X7O!&>50!s6-I!s6'!&>5P7O!&>5&!s0$C!s0'!&>5'7!&kq%Jm!&>8$JnO3SJo!%$5Y!,Oz-CuO4SJp!%#i,JqO3SJrO3SJsO3SJtO3SJuO3SJv!$mx+8!,Ly/7!y~+7!$mz,!sB,1!,Ly08!,Lya>O!,LyY7!,Ly37!,Ly:!,of$JwQ!'Ke'!sc'SJx!#JP$!sC4{O2SJy!,Ly$JwQJx!s+$yQ6~!s/$w!,/h%JwO!,LyI!vv0!,Ly/!tm$!,Lyn@!'K3$aO!,Ly}9Q!&9Q$!4J+%9O2SJz!,M+A8<O!,Hy88QJn!,L|$!#3A%JoQ6HQJu!zc0!,Ly,!/RH&!,Ly~!,Ly;4!t^$!,Ly~!,Ly$!w%'Jz!,LyA8=!vv@H!vv1KQJt!v6H!,Ln:>O1f!'frP!'}Z$Jn!,Ln$J{!s4'!,Ln2!t~%K!t~1NQJs!xv0!%4T,7!#;e'7!/R:-!sB+1!,Lk0!#4[]Hp!#4[Y!tZ+8C!#4[%!s8-!,Lb5!#4[%|Q!'rB'!sc'SJ}!#4[%!sC3JO2SJ~!#4[%|QJ!s+%~Q6~!s/$|!#4[&|O!,L\I!vv0!,L\/!#4[$!,=E-!vf<!%/JL!%7klDP!%-|0K0!#DR'!%6ox!,IE%!%5hZ@O!$Ng&!s0$G!s0'!$T[2@O1f9fAp!'f3/4!%,wc!#4+I!,HhB5l!,Hh3!~44N!~41QQJr!~40!%6x,7!v3+7!/Vy,!sB,1!,Hb0!~4^!sf$!~4W!tZ+!~4+!s8-!,HY5!~4%K!,~h$!sc0SK!#h:%!sC4JO2SK3!~4%K1QK2!s+$3Q6~!s/$1!~4&K1O!,HSI!vv0!,HS/!~4y!%:2kDe!~424!~4,!%9cw!,G6$SK5Q!%90Z@!}q/!~79!~U'!~7~!~7Cr!~7FP!~7BQ!~70CtQJ!'HnHDnQD!#I~/!#<S+!}O,f;!,CtUJn!,Ct$J{!t}5Ct!t}0!#MD+!#X>P!&PIqE!5jQ$H!$y&O!-jY$!s[+!%a?X1TQ!+Wx$Q1T!--%%!{W;!wrD7!wrYCu!wr:Jp!+Bi+JoO2!$o|:!sS$!$o|'JvO3O4SK6eQK!+B^'m!sF&JpQF8O3SK7!$o|09Q5lQK7O4SK8eQK8Q!+Ai1;!&_r$K9!+Ai=;!+Ai$K:!+Ai$K;!sG6`O2SK<!+Ai$K=!sG6gO2SK>!+Ai$K?!sG6kO2SK@!+Ai$KA!sG6pO2SKB!+Ai$KC!sG6tO2SKD!+Ai$KE!sG6wO2SKF!+Ai$KG!sG6|O2SKH!+Ai$KI!sG532O2SKJ!+Ai$KK!'_>$KLO2SKMO2SKNO2SKOO2SKPO2SKQO2SKRO2SKS!+Ai$QQ:ZQK;QKSp+01M!s4$=QKRp+01I!s4$?QKQp+01E!s4$AQKPp+01A!s4$CQKOf|!s1$EQKNfx!s1$GQKMft!s1$IQKLfp!s1$KQ4mfo!+AfC!xf$Q7U!xe1K:!$M'%7T!+A@5K<!sD-!+A@3K>!sD,!+A@4K@!sb-!+A@3KB!sD-!+A@3KD!sD-!+A@3KF!sD-!+A@3KH!sD-!+A@3KJ!sD,!+A@BKTeQKTeQ;2Q7T!y+%;7O3SKUeQKUQ:!+A=i!-EX$KV!#Z\+:!+A=&KWO2SKX!s[1H!s[-Y!#M\+:!+@`&KZO2SK[!s[1I!s[-\!#C'+!s[,]O2SK^!{M&_O2SK!~F$aO2SKbO2SKcO2SKdO2SKeO2SKfO2SK!~H$hO2Q!+A:a!+36t!+A:4!t2P!/Lx%@QKh!s/$!+A7^!+8Et!+A75<!uTVBQKgQ!+A4f!+4gu!+A4E!6DY%6!unTDQKfQ!+A1v!4?yV!t`$FQKeQ!+A-v!#`v$!t`VHQK!4Mr$!+A'b!4;Rs!+A':7!{hVJQK!4Kc$!+A$c!4+Ds!+A$:!'{U$Ki!+A$-G?O2QKi!+A$+!sK$!+A$0]p+01_p!41t-26!+A$P!vQ$NQK!/_[$!+@}c!4#Js!+@};5!y1VRQKa!s/$!+@zc4!u^u!+@z94!u^UKXQK`!s/$VQKW!{iP!/j9-p!8/|$!u^s!+@h5!8cP$!tG]!um&[QK_!s/$YQK!6g&H!+@e0A!#PN'!tS&!+C^s!%=t_!#gZ-!%=Mn!+?/%!%<vTA!#Sl'A!#gA5A!%Wd'!#\'$5!%<vTK^!%<v%K\QK!#5C$!w+W1sQ!%<PO!#`U,!%<%uK5Q!%;cZ!z_0!0BUB!wA%!0BR%!%;ck1!+8_0:w!+=j$K!%fx%Kj!+:|9:w!+=j$K!/wr%Kk!sO>;O2SKl!sO&l!sO><O2SKm!sO&m!sO>=O2SKn!sO&n!sO>>O2SKo!sO&o!sO>?O2SKp!sO&p!sO>@O2SKq!sO&q!+=j9:w!+=j$Kr!sO&r!+<p9:w!+=j$K!%\z%Ks!+=j9:w!+=j$Kt!sO&t!sx>OO2SKu!sO&u!+=jEKveQKveQ=4Q:w!+=j$KweQKwQ!+=j:<O!$3F&!s0$C!s0'=c!+=[&K!3x6%Kx!+:_0K!$Lg$!s{S!+=[,K!3x>%Kz!+<^0K{!t$X!+=[$K|!s{&|!s{2}!s{X!+=[$K!3xD%K~!uz1L0!#Tt$L1O2SL!x4$!+=[,<!+=[D!sI&SL!+GQ%L3!+:Z1KyeQ:ZQK{QL!t'%T!ty,f!+=[A!t'+!+H,%L4!+<V1K{!t'%}QL1Q!+=[-<!+=[D!t'+5!t'&5!t'3}!t'$!vA$!v5&=c!v-=!sB%SL!+I/%L6!v#2L0!+=[A=e!+:S&L!+IJ%L7!3jfCe!+:S/L!+IZ%L8!3j2Ce!+:S&L!+Ie%L9!sZG!+:S$L!+Ip%L:!+:S;L;eQL;eQ=bQ<u!+:S$L<eQL<Q!+:P-=Q=eQ;6!3\9&k!7I%%=lO3SL=!3e`$L>O4SL?!3e`0nO2SL@Q!3eL~!3eL\!7ee%mO2!%hZPLSLA!tz&!3eT0!sq$!#ng4LSLB!#^Z/!50fs!+=H5!5,]Q!yX,!3c-%e!$;D$LC!uL&!sD$`QLC!+=H3=eQL=!+=H,!3by&L>O3SLD!+=V+!y\$!3bo'!sE%E!3bo%eQLE!+=d4L?!+=d2!%aa&>0QL>Q>1O3SLFO4SLGeQLG!+=oG7O3O3SLH!%TP+LFp+02?Q=ZQ5iQ=[!%TP/>!%TP%6ZQ3?O1SL!3Zd-!%TX+!7S+%!8LT$L!%T/&!0%pY9Q!%Te16P!s/'!se'6!%V/&CuQ>L!$I<:O3O!%T`2!3MV$L=Q!3MV+LK!%Ts/YO9SLLQK7!%Ts7!s@$O4SLM!%Ts:!vy%!+=@4=ZO2QLFO5!%U4,LM!%U4GFWQ>mQLLO1SLN!%U4>L!%w@%HO3SLO!#m8%>rQ!&_E2Q!%E:-?QFWQLL!%B4'IJ!%Oh3FWQ>w!tO&PO!%B<%!,/s$?Q>z!s@&Q!%U?I>lQ!u=0LO!0+AC!tm-!0+A8!te,!0+9&!t]:!$Z]8!&dx3C!{f&B!&dx$L!2we$Q1!$[&Xp+02A!&d6@Ef1O2SLS!wo1!u0-!$Zt,SLTf!%UG,GO!vn4!xh+!sw3!vy0B!sa$!vy,LR!%Y:4O!vy-GO!s\%!vy4!tW&?:QLN!%UR,LOQ!3>k0!tL0C!sV$!tL,!0+T,!%UR':!tL-!0+T&!tL2!x?JG!x?&F!x?&U!x?dE!x?AI!x?%V!x?IW!%UZ%iQLN!%UZ,!x9+?HQ!sq3!vk0FQ?G!x90U!%Ue4G!vk/!%h'$!vk4!tE3MQ!36d2Q!%\+3!x2/@!%Up4L!tE/L!s\%!tE0!x0JK!x0&J!x0&X!x0dI!x0;?Y!w|G!%Ui$!vJ,!+5z&!'F@5!vS0JQGr!wr0X!%U}3Gr!},/r!s\%!vS1!%[S3!wM/R!%U}4[!wM/!%[S%!sx-!wKJO!wK&N!wK&Y!wKdM!wK;Gx!wKJ!u}+M!$br%N!$br~!$brXLO!$br0!s6-I!s6'!$brPL!#SV'L!#SV'L!$br-L!'z%,!z,0Y!%Y+4c!y3/c!vb%!y30!%]f2=Q2W!#D@%Z!y-&!sP$SL[!2uN2!s[2!%^C$LI!t=+!%^C%!+4P9!%^0,>Q!t:%!2vb&!y3%ef0O1QL[!2qx-3@QLZ!$G3%3?O!3a?1@!2qj'LZO!2qj/L\!z=&@wQLZO3SL]!%PH%LZQ!+5/'!2p<,!+4p%!2p;&!uo$Df1Q3@f0O6!sV'!2t6+?Q3@p!2t6,!'6b>H1!|jdS!#:A@!';V7!|s5f@!'5-5!%_b,A!1`^,L^!u$aR!'3i%!'0R3!+@V4!tw,!wI%!'3`'!wf/!w6&!wg'!tiY!sh$!w}$O;SL!6&`/f!,YJ%L`!$>_$L!'EX1v!w1&!1rc5SLbO2SLcO2f0Q:ZQL_QL!}1$P!s4$aQLb!%W]&!si$S!+'$-eQL`f8!+&y9!+&gEHC!+%z/SL!']:$2O6!u6%f:!'2~&Ld!'2~-!w7$!'2v'!s$'!|M$!$}~~!$}~~!$}~O!/bi\p!&at$!/`i9SLee!s2$o!$wZK!sU$l!&wJL!uF9!8aZ\4@O;Q!8\U8ei2p3Hlt!s6$p!$yG&!%/f&!8gM$!$yG20!#=S%1!#=S~!#=SW!8]\$!#=3<!#=/0!8^w$E!s0+C!s0'!#=/&1o!+82-LfO3SLg!$xx6!/IP-GO4SLh!$xT,LiO3SLj!$_U+0!$x@-1!%:='1oO1f9!$x@-!t[%!$x@00!$x@a6!$x@Y!tZ$!$x@/!s8&!$x@4!8be%LkQ!$DE&!sc+SLl!#G7$!sC4{O2SLm!$_U$LkQLl!s+$mQ6~!s/$k!$_U%Lk!$x@I!vv1!$x@-!tm%!$x@n8!$&f$YO!$x@}!+?8&!+Bd'2!#Ga~!#GaX0!}4O!8gw$E!s0+C!s0'!#G='0!}40n!#fg%o!/I3DLn!/I3>0QLf!${5/LgQ6HQLi!}X0!${5,7!${5z7~Q!7b1?!&>2$1!7b1~!ym'Lo!/I#DLn!/I#>!vu%H!vu0!#5^+!v:H!~1%!%eA>!$`kU5E!&R~/!#q8I[!s[0!$0+H!u6&1T!'>9%Q1T!&Z4%!#py3:!#76-!%8],!$EIP!$`R$Lf!w]$!s1'CO2!w^5Lh!$`Z+Lg!$`Z&!$_g+!sK$!$`R'LjO3O4SLpeQLp!,|221QLnO!,{~&LhQ:UO3SLq!$`_01QLnQLqO4SLreQLrQ!$`_13!$`_$Ls!$`_=3!#H~%t!#H~%u!sG6`O2SLv!$`_$Lw!sG6gO2SLx!$`_$Ly!sG6kO2SLz!$`_$L{!sG6pO2SL|!$`_$L}!sG6tO2SL~!$`_$M0!sG6wO2SM1!$`_$M2!sG6|O2SM3!$`_$M4!sG532O2SM5!$`_$M6!$&B$M7O2SM8O2SM9O2SM:O2SM;O2SM<O2SM=O2SM>!$`_$IQ:ZQLuQM>p!$`C&LwQM=p!$`C&LyQM<!$`C$L{QM;!$`C$L}QM:!$`C$M0QM9!$`C$M2QM8fl!s1$4QM7fh!s1$6Q4mfg!$`YC!x`$!#:c+3!#:c~!#:cX1!#:cO1!#:c'1!#:c'1!#:c-1!#:c-M?!,}h5Lt!v1&M?!$cN5Lv!sD-!$cN3Lx!sD,!$cN4Lz!sb-!$cN3L|!sD-!$cN3L~!sD-!$cN3M1!sD-!$cN3M3!sD-!$cN3M5!sD,!$cNBM@eQM@eQ;2QM?!yG%;7O3SMAeQM!zy$!$cNg2O1O2SMB!#Ej'22!$cN&MCO2SMD!}&&EO2SMFO2SMGO2SMHO2SMIO2SMJO2SMKO2SML!$b2d3O!$_]s!$b23!t2P!$b2'MLQ!$b2b!$Pbt!$b25!$P]U;BQMKQ!$b2f2!uXt!$b2E1m!tI%!$b2VMJQ!$b2u!t`%1!$b2WMIQ!$b2u!#Gv$0!$b2WMHQ!$b2e1o!y2u!$b27!t7Q!$b2'MGQ!$b2f1n!u]u!$b28!8C-$MM!$b2-7RO2QMM!$b2+9!$b24Up+01Wp+01Xp+01Y!u'%<!vQTNQMFQ!$b2f1m!vQu!$b28!t8Q!$b2'MEQ!$b2f!,vCP!t8I!$b28!t8Q!u^%MD!$C^%MBQMC!{iQ!#>y&9O!,|'/9!t[%Z!umu!$bA59!$bA,!tGW!$Xd;!#Ak/!5OG'4!#I5~!#I5X2!#I5O2!#I5'2!#I5'2!#I5-2!#I5/N!$[M$M!&Ew%MO!$X_9MN!$[M$M!,`}%MP!sO>;O2SM!,`m%MQ!sO><O2SM!,`b%MR!sO>=O2SM!,`W%MS!sO>>O2SMT!sO&T!sO>?O2SM!9'O%MU!sO>@O2SM!5Av%MV!$[M9MN!$[M$M!5AB%MW!$ZS9MN!$[M$M!5@t%MX!$[M&!#JN:YeQMYeQ=4QMNQ!4l%$!4uKv!4ll8SMZO2SM[eQM[Q!$[h:4!z1+4!z1+4!z1/!5&Q$M!5?m%6SM!-wA%M!5?m0SM^!t+$!t2OM!5@6-6SM!5?Z%M!5?Z0SM`!t$X!$[w$Ma!s{&a!s{2b!s{X!$[w$Mc!s{&c!uz2d!#NW%eO2SMfO!$[w04!$[wD!sI&SMg!t/&g!$Xv1M^eQ:ZQM`QMfQ!$[w-4!$[wD!t'+!0J,%Mh!$Zr1M`!t'%bQMeQ!$[w-4!$[wD!t'+i!t'&i!t'3b!t'%d!$[w+M\!v-=!sB%SM!$iY%Mj!v#3d!,rTG6!#8a~!#8aX4!#8aO!zK=!#8U'k!$^X&M!$l+%Ml!$^XBMk!$^X/M!$l<%Mm!$]|BMk!$^X&M!$lG%Mn!sZG!$^X$M!$lR%Mo!$^X;MpeQMpeQ!5J;'5!x0~!x0Z3!x0P3!x0+3!x0+3!#6`-3!$;v-=fO2SMqeQMqQ!$aB-5QMkQL>O4SMr!#DC%!$`pKQLAQ!$^J1!%+at!$^J4!%+[R!yJ+!#yN$Mk!#va$Ms!$^J0Ms!$^J3Mk!$^J/!$^<-!vV%!$^-%!s1%!$^-3Mr!$^-2!s\%FO4SMteQMt!$]x15qQ>7!y%$!5?M&!5@?0<Q!5?I$SMuQ;7QMZ!$^&%7!{+~!{+T5!{+ASMv!5>w/5!{,+5!{,+5!{,/5!{,+!$`T+6!$`T%!$`L9!$`?j5oQ5p!s|+5oQ5q!s4+!$`I-!1c6>!$`>'6LQ!#C0|!5038Q!$aA1XO9SMwQLq!$aA7!s@$O4SMx!$aA45q!$eC$QMu!$aA+MZ!$aA%Mv!$aA4Mx!$aAG!#73$8!#73~!#73X6!#73O6!{++6!{++6!{+/6!#Mx/yQ>mQMwO1SMz!$d->MzO!$d-'M{!#mp%!,u4':!$TFA7QMyQMw!$M?'!$RU,8!|W&7Q3!,Vu-!$^d&MyQ>w!to&|!$LG&My!sX%>z!s@&}!$dNI!&5o~!&5oc!xRD!&4q&M~Q!ws0!wV5;!wVB8QM~!wV:9!wV&8!wV:~Q!wN-~!ss&!wF9QLef!4zI3!9$}~!9$}]!wCD!9#|&N0!wC=!9jS2!w:0:QN0!w:/4O!v{4N0!v{-N0!s\%!v{4!vm0!7L&~!7L&]!vmD!7K+&N1QMz!$iO,M{Q!2z20!vb0;QN1!vb/BD!vb+!#{g&N1!vb/1!s\%!vb2!$I#8!1%3\p+02=O;Q!0~\9!,zt,!5lw~!5lw]!wuD!5kv%QMz!$ja,!{a+?HQ!1%b2!w}0>!ut&!5uN~!5uN]!utE!5tY%N2!z;/C!+yD+!$lw&N2!z;/2!ur%!z;3!v[3M!$y;B!v[%@!v[~!v[Z>!v[G!//D&N3!v[/!${Q,!$,u&N3!v[/3!ur%!v[0QLT!$m0$!v[,XQ>}!v[>B!v[&!-LJ~!-LJ]!v[D!-KX&N4!v[/L!1tT4N4!v[/4!ur%!v[1!$xp0!v6%!58G~!58G]!v6D!57R&N5!v6/!${-,!$qS&N5!v6/5!ur%!v6-Q!$xn$!v6'E!v6&!-@5~!-@5]!yFE!-?7$!yC0!$zN+!/9}0!50~~!50~]!xjE!50$%N6!xI/6!w}%!xI/!y'&!$|#+=!$oM%!56c$O3SN7!$pa2!sS/!vK/!50H~!50H]!vKE!5/G%N8!$rw,N8!u|%!$rw:!'[1+!$rw&!5&u$O!$rw/N7QL\Q!$q~7!$|f,!$q~%J!sg+!$q~6!#KF,J!#KF%I!#KF0!$r=&I!ty'!$r==?]!$r=cK!$|%;tO!$r4YRQ!$qxbJ!$qx:?!%/1=!vr%!$qx'!w`/!vq&!wa'!tiY!sh$!w`$O;SN9Q1SQ!$q`4!%'|2SN:O2SN;!$qW&N9QN;!y~%!$qW$N:!$qW/K!$qW-]!$qW7@!'+}$!$pu5@Z!$pu~!$pu~!$puw7!zA_1!$nW>q3Hg!$py$q!+hnMBp!:T@$p+01XO6!%/TH1!3Z/%1!3V^%3!:tUdm!:tUA21!$}jH!v%$r3C9!$@D$ri2s4C18!ul%si2t4C17!$hG$ti2u4C10!z=%u!s+%i2v5C594!s;%vi2w3_H!05\$wi2x2M!&z6$x!y97!y_/i2y3_H!s3%y!sSEz2_!:-]$z!sRE{2H!:ky${!{4?2!sR$|3KIL!s3$|i2}3Kh!9Y@$}i2~3Kw!s3%~!tA+!&|R9i303KwrpB0130!sSE13Kin!sS$1!sSE23Khl!sS$2!sSE33Kp!sS%3!sSE43Kw!sS%4!vr?!vF$353P25!sS$5i363P24!s3$6!w$+!t5<73P23!sS$7!#3cBi383P2!zg$38!xVD393P2!z8$39!sSE:3P2!s3$3:!sSE;3P19!sS$;!sSE<3P18!sS$<!uWE=2P!uV%=!t#E>2P!s~%>!sR=i3?3HL'pB213?i3@5Vwr!:<@$3@i3A3Vti!s3$Ai3B6Vinlen!s6$Bi3C3Va!sC%Ci3D3Vn!s3%Di3E3Vhw!s3$Ei3F3Vih!s3$Fi3G3V!3_-$3Gi3H3Vsl!s3$Hi3I5Vlo!3\}$3Ii3J4V!3\b%3Ji3K7Vhshift!s7$Ki3L6Vhmas!sU%Li3M3Vh!sq%Mi3N3Vh!sa%Ni3O6Vw!sP+Oi3P3Vp!sP%Pi3Q4Vwsz!s4$Qi3R3Vw!sA%Ri3S3Vw!sk%S!#7ZE!4l@%;Q3;!4Dk,;!4g@$1<ef!;b~%@x!#7o_f!;b{'!,lV7!;bxKei3T4Lil!}U$3Ti3U4Lai!s4%Ui3V4Ln!s4&Vi3W3L!vm&Wi3X3L!v5&Xi3Y3LIN!s3$Yi3Z5Lstrm!s5$Zi3[3LHD!s3$[i3\3LPV!s3$\i3]2LW!s2$]i3^2LS!s2$^i3_3Ls!z8%_i3`2HL!zz$`i3a2HK!s2$ai3b2HW!s2$bi3c3HRI!s3$ci3d1s!s1$d!uZ$Gi3e4reg!s:%eo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fwCE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrU.f_fill_window + 0x68))] [].

Definition restored : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

(* 1.4 UBSan: the epilogue also restores s9 from 8(sp) and pops 96 bytes *)
Lemma epi_run : forall regs m s,
  RI m s -> getr regs 2 = zw (sp - 96) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x408)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ (forall r : reg, reg_in r restored = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HF & MF & _). unfold FillWin6uA.FRM in HF. unfold mapped in MF. trim.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 0 8 8%nat _ HF eq_refl eq_refl) as C8.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 1 16 8%nat _ HF eq_refl eq_refl) as C16.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 2 24 8%nat _ HF eq_refl eq_refl) as C24.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 3 32 8%nat _ HF eq_refl eq_refl) as C32.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 4 40 8%nat _ HF eq_refl eq_refl) as C40.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 5 48 8%nat _ HF eq_refl eq_refl) as C48.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 6 56 8%nat _ HF eq_refl eq_refl) as C56.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 7 64 8%nat _ HF eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 8 72 8%nat _ HF eq_refl eq_refl) as C72.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 9 80 8%nat _ HF eq_refl eq_refl) as C80.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 10 88 8%nat _ HF eq_refl eq_refl) as C88.
  cbn [nth FillWin6uA.fr_vals] in C8, C16, C24, C32, C40, C48, C56, C64, C72, C80, C88.
  clear HF HRI.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  symex s6u_segs fwCE 20%nat NoDirs
    [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38);
     RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)]
    [(2, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64)]
    NoRegions
    [sp - 96; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25)]
    NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x408)) : word) m s6u_rom) R HR Hfr Hms.
  exists R. split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
  symex_reg HR (18%bv : reg) as A18. symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
  symex_reg HR (24%bv : reg) as A24. symex_reg HR (25%bv : reg) as A25.
  split; [rewrite A2; f_equal; lia|].
  symex_reg HR (1%bv : reg) as A1. split; [exact A1|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A18|]. split; [exact A19|]. split; [exact A20|].
  split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|].
  fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].

(* [comment removed for export] *)
Local Ltac cell_tower_at :=
  match goal with
  | |- cell _ ?m ?a ?w ?v =>
      match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
  end; cell_tower.

Definition pro_clob : list reg := [2; 8; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

Lemma pro_run :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m1, msteps s6u_segs (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x68)) : word) m1 s6u_rom)
    /\ RI m1 ds /\ CSTL ds /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead ds)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs0 r).
Proof.
  intros H1 H2 H10. open_fw. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. open_wf HW. open_ub HUB.
  pose proof (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW) as Hz.
  pose proof (fp_map _ _ _ _ _ _ _ _ _ _ _ HFW) as MF. unfold mapped in MF.
  cellS Hz dsl_w_size C80. cellS Hz dsl_lookahead C180.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof (u64_range ra) as U1.
  pose proof HROM as HROM0. trim.
  symex s6u_segs fwC 40%nat [false] [RVal (EVar 35); RVal (EVar 36)]
    [(1, EVar 33); (2, EVar 34); (10, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 32769); (36%nat, 65537)] NoRegions
    [S; bv_unsigned ra; sp; ws; ds_lookahead ds] NoVals (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))) F0'
    (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) R HR Hfr Hms.
  all: try solve [fam_bounds].
  all: try solve [rewrite H1; rewrite zw_u; reflexivity].
  eexists R, _. split; [exact Hms|].
  lazymatch type of Hms with msteps _ _ (mkst _ _ ?m1 _) =>
  assert (Hag : agree_out [(sp - 96, 96)] mem m1);
  [ repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
    apply agree_out_refl
  | assert (Hgr : forall x, mem x <> None -> m1 x <> None)
      by (intros x Hx; repeat apply wbytes_grows; exact Hx) ]
  end.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW'.
  pose proof (f_equal (@arr_len Z) (eq_refl (cs_input (ds_strm ds)))) as KIL.
  split.
  { unfold FillWin6uA.RI. destruct Hz as (Hsc & Hw & Hp & Hh & Hzs & Hin).
    split.
    { unfold zst. split; [|split; [|split; [|split; [|split]]]].
      - eapply (dsl_scalars_agree s6u_segs _ _ _ [(sp - 96, 96)]); [exact Hsc | exact Hag | | lia | unfold dsl_SIZE; lia].
        apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
      - unfold dsl_windowA in *. rewrite Vwl in Hw |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hw].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_prevA in *. rewrite Vpl in Hp |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hp].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_headA in *. rewrite Vhl in Hh |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hh].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - eapply (zsl_scalars_agree s6u_segs [(sp - 96, 96)]); [exact Hzs | exact Hag | | lia | unfold zsl_SIZE; lia].
        apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
      - unfold zsl_input in *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hin].
        apply disj_franges_cons; [lia | apply disj_franges_nil]. }
    split.
    { unfold FillWin6uA.FRM, FillWin6uA.fr_layout, FillWin6uA.fr_vals. cbn [fields].
      clear - Lsp; repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
    split; [intros x Hx; repeat apply wbytes_grows; apply MF; lia|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split.
    { eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. clear - Hx; lia. }
    split; [exact Hgr|].
    apply (proj1 ROM_local mem _ HROM0). intros x Hx. apply Hag. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx]. unfold FillWin6uA.LF. cbn [in_franges]. clear - HG; lia. }
  split; [unfold FillWin6uA.CSTL; repeat split; assumption|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20. symex_reg HR (21%bv : reg) as A21.
  symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23. symex_reg HR (24%bv : reg) as A24.
  symex_reg HR (25%bv : reg) as A25. symex_reg HR (10%bv : reg) as A10.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A20|].
    split; [exact A21|]. split; [exact A22|]. split; [exact A23|].
    split; [rewrite A24; rewrite ?Z.mod_small by lia; f_equal; lia|]. exact A25. }
  split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fill_window_high_wf : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bs : forall s,
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_false : forall (r : reg) l1 l2, reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

(* [comment removed for export] *)
Theorem fill_window_correct :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', msteps s6u_segs (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWin6uD ()) [] "#'7Cp%1p%2p%3p%4p%5p'2p'3g00eFS10g002iS11g000\S12g001_S13Q!s%1g002DS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g01TBS1;p,5regs0g01UIS1<Q!t&%:S1=!sy$!sq&>O1S1?g00@IS1@!s=$g01UlS1Ag03mhS1BQ1?Q!sA&O2dO3S1CO2p,2raO3Q10Q1:Q!t=,Q1<!sV'!t3,DQ1AQ!so&D!sj&EO2g01VHS1Fp,2spO1!stD!tz$GO1S1H!sw-H!sw&IO2Q1Fp,1SO1O3g04;oS1Jp,2dsO1g00Yfg00?7S1K!sv'!s%+=Q!w74!s;-=!s+'!uD&LO1!s$1S1MO1S1N!s<3O!t77=Q!sO5P!t`:=Q1MO!t;4Q!sT76!sJ1Rp,3memp,1S!v|$p,1pp,2zp!v-$p,3HFWO<g006dS1Sg008BS1T!vK,9bS1U!s5&!s,%3g04=@Q1KQ1OQ1PQ1QQ!t4MF\S1Vg01BMS1W!t4+4>OS1X!xv$@oQ!tM+Q!tH1f1O4g00ABS1Yg00CGS1ZQ!sl+O2g04@3f6f5f4O3g01X0S1[g0000!y5$:O2S1\Q1\Q1[Q1:g003LQ11Q12!vS&S1]O1S1^pB1000S1_Q1_g00@gS1`g01XJS1aQ1Kg01YSS1bp,2fx!z^09!wV1=!yf4!y`5!yc,c!wx'd!s/'eO!x`2O1S1f!{W'9Q1f!{W$Q1:e!wE%g01ZZS1gO5Q!tm&f1!tg7!ta2!t68h!t6-h!t6+S1if0Q1gO5O3Q1`g005TS1j!xlB2ra!vF'p,3ROMf0!w{%;S1k!sm%;ES1l!sU'dsO2S1m!s@%<WS1n!t%-!xw&S1oQ1`!#3-'f1Q!~V&!y$-1S1pO3!xR$?O1S1qQ10g01]OS1rg01]oS1sf0g04AQS1t!z=$`YS1uO3S1v!t%,3f1O2S1w!#4=,!s8%xO3S1y!yE%i201rpB1120S1zO2!s$'i212m1pB0121O2i221R!s3$2O2!zF$!zO+_!s%$`Q!yz$Q!yu:fQ1AO3!w5%!wM$S1{!xZ5h!sL$S1|!wr/Q!w1$Q!vu$Q!v[5!#6]$H!s`&}O2Q!vZ%!uA-!u;'S1~!u9%!u7@!tf-!xp$!tZ1!tH4D!tH%20O2S21Q!#8Z,S22!sY$q!s\$rQ!wz&C0S23O2Q!wu$24Q!wO'!wJ%!yR$1d?S25!#4X-f0!y`%!z^&g04DBS26!yG'9!t7$S!#406Q!sL,3S27!sO$!zo%!s@-2S28!s@$J!s;-1S29!t]%geS2:g01i2!|93dsO4S2;!xG%f0!vC&:g01jBS2<!up$^!sD+1g01j[S2=Q1]O1S2>O3O1S2?Q!sP'f2f1O1Q!s?%!z^'31x!v:$3!}:'O1!xJ,O2S2@!zp'42m'!xP$4!xc&2S2AO2S2Bf0!x\$~!x_A2Q!z9?!~'32O4S2C!y+02Q!z@-qQ!}C/4!}1$2DQ1xO3!x`/!zf3Q!t|%!tp94!tpP4O4S2E!tp04!tp=6!tp%F!tp>!tb85Q1|f1!tb/!#6VT!#=9%;!uC>5O4S2G!uC05!uC=7!uC%H!uC<!w,&!uC37Q1|f3!uCa4!uCE8O4S2I!uC08!uC=:!uC%J!uC=!twY5!twE9O4S2K!tw09!tw=;!tw%L!tw:!w:&!twU7!twE<O4S2M!tw0<!tw=>!tw%N!tw;!t6==O4S2O!t60=!t6=?!t6%P!t68!v,&!t69@O4S2Q!t60@!t6=B!t6%R!t69!t-7AO4S2S!t-0A!t-=C!t-%T!t-6!u<&!t-3CO4!t'0D!t'=F!t'%U!t'7!si/E!si=G!si%V!si4!tl&!sN+!si=J!si%W!si4g04Eag025TS2XQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g0263!#NH4!s$~!s$~!s$~!s$~!s$~!s$XS2YfIfE!#;w%fOf9f5fPf1fNg00TnS2Zg02EWS2[g02F7S2\O1g02FcQ!s0&GaQ2Zf1O2g02H?Q2Z!s<$H]g02IAS2]!s8'IlS2^g02JKS2_Q2_g02JkS2`g02KKS2aQ!sQ&Q2^Q!sG$Q!sB%oS2bQ!tT$LZS2cQ2ZQ1ZO2g0311S2dg02Nj!s;$4O2S2eO4g02P0S2fO7Q2=Q2_O1Q!t+9Q!t#'Md!s-%OMS2gQ2ZQ!s+&!t;%@!#Wj&8!vP'hO2!sC-!#YU'2iO2O3!s@-4O1!s8%eO3Q2d!sZ1!s%%7!wN,jO2O4Q2fO7O8g02Q7!u&,`!v|$QYf0f2g02RKS2kQ1rg02ReS2lO2S2mQ10!s9%SEf0f2O2Q2lO3dg02T1!vS%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#V\$8!so$YQ1Zf0O2Q1Yg011WS2ng00CeS2oQ2oQ2hQ2iO2!ux,f1O2Q2jO2!#=@,8f0!#Y;+fNO2i297__arith!tG$9Q1YQ2nQ1X!#_e02i\Q2YO1O2eO<!#X+EfKQ1ifGQ!#]HA=!s%1!#^}-dO1S2p!|L;q!#]Z+2q!#]Z+2r!#Oa0!#]UUg04G@Q2Y!sH$!#V,+O3S2sO;S2t!t#$!#Uv&sO2S2u!s9$!#VZ9sO3S2v!sH$JQ2sO1S2w!s4$o!#XF3HdS2xO!#XF&y!#BW&wQ1;fMf!{;$!x:-3!#Q'+!#Rw%!#U&'O!#\oFfLQ1|fH!wi9!w#$O3S2z!vo&S2{!vr%!uw%!uj%!uN%!uF/!u+2N!#D`$|!u/KQ!#W-'!u+<NQ1|fJ!u+%!tbXP!tb%}!tbE!tT>OQ1|fK!vZ12Q!vL+!teA2C!te02DQ1;fQ!te%~!teC!#XK5!tN&QQ1|fM!tb14!tbLE!tb1FQ1;fS!tb$30!tb=!tT5RQ1|fN!tT15Q2z!#XNcQ2!#R=%!u36G!u31HQ1;fT!u3%1!u3;!#X,/!tw&TQ1|fP!u317Q2z!#X>c!u3?I!u31JQ1;fW!u3%!~P<!tVZ5!tV?K!tV1LQ1;fX!tV%3!tV9!#WT\!tV?M!tV1NQ1;f[!tV%4!tV:!so9O!so1PQ1;f\!so%5!so7!uE%!so6Q!so1RQ1;f_!so%6!so8!sg3S!sg1TQ1;f`!sg%7!sg5!tV&!#4w-!#V:2DO4!sy1UQ1;fc!sy%8!sy6!sq=E!sq3VQ1;fd!sq%9!sq3!tj&!sq9H!sq3WQ1;fg!sq%:!sq4!si7I!si21;fK!sf%;Q1;fh!s2%<!sr1!#YW9K!t]3|Q1;fk!si%=!si1g04JDfMfIQ2sfAf9f=f1O7!#<5FOQ2r!#8Y2!#wB=!#y--=Q!#@p;3>!#@p+3>!#@p+3?!#@pe1[k!#?q$3@O;S3A!sp$!w5'1Q1EO2Q1FQ2n!sy$!u<4LO1S3BO1S3C!t~&2O1S3D!#[x%!#@a,1_<S3E!#@a&3F!t4'wQ!#;/1!#b4%!#@UVPQ2zfL!wF9!vd$O3S3G!#@U&3H!vW%!uk/21Q3DO3S3IQ1qQ!tt/1;fR!yE%J!t}E!#@KERQ2z!#;c&!tX1!tJ5!#:X1!tA2!t3>SQ2zfO!#@&2!uy+!uv51;f2Q20O2Q!x2'!tV+!#@&$Uf!#ES2!t\0!#?y<UQ2zfQ!#?y2!tYA4!tY$S3K!t\6FQ3!tV8!tH5VQ2zfR!#?m23G!#?md3@!#k+%!u#'5!u#&L!u#6HQ!#<&1!#iM-!u#0XQ2zfT!#?a23G!#?ad!u#48!x[;JQ!#<P1!#j;+!#?RV!tG49!tG;LQ!#=$10!#?C_!tG4<!tG;NQ!#=X1!#jp2=!s`;PQ!#=Q1!#jg2?!s`;RQ!#=810g04KcfAf=Q3@f5f1O5!#5O,!{@3BQ3?f>!y?10!$&f$>!yA/!tV'0!#7v&!v]$!$<1$!sE1!$=A-!s@1!$<H'6O1S3M!$<@+3M!$<@$3NO2!$<z-3NO2!sm>=Q15O1S3OO1S3P!su-P!su&Q!su2Q!su@3Q3O!#;t$R!sr-R!sr&S!sr2S!tiB!sr'T!sr-T!sr&U!sr2U!tfB1G!sr%V!sr-V!sr&W!sr2W!vQC!sr&X!sr-X!sr&Y!sr2Y!tfC=!$AY$3Z!sz%[!sz-[!sz&\!sz2\!vVC!sr&]!sr-]!sr&^!sr2^!sr?3CO1S3_!sm-_!sm&`!sm2`!taCB!ta%a!sr-a!sr&b!sr2b!sr%!#Z&1MAS3cO!#@G&d!t7,2!#>N$eQ1;fD!#;^:!s$7!#@b5!~93CQ3Gf?!~98?!~99!#4^$!$5h,3f!v5<4O1!#AD%g!~O+S3h!sV8!~J$O3S3i!vL2iO2S3jO3S3k!s_9P!s_&l!s_2lO2S3mO3S3n!s_9R!s_&o!s_2oO2S3pO3S3q!s_9T!s_&r!s_2rO2S3sO3S3t!s_9V!s_&u!s_2uO2S3vO3S3w!s_9X!s_&x!s_2xO2S3yO3S3z!s_9[!s_&{!s_2{O2S3|O3S3}!s_9]!s_&~!s_2~O2S40O3S41!s_9_!s_%42!s_142O2S43O3S44!s_9a!s_&5!s_25O2S46O3S47Q1qQ!|%+!{x%E!{xU!#G]+!{u3EQ3GfA!{u8A!#Dn-!{Y$!{/%!zT%!yy%!yF%!xk%!x8%!w]%!w&%!vO%!ut%!uA52V!u;K!u,5FQ3GfB!u,1!$@w%B!u,-2!#?O01Q!}M-!s@3iO2Q3j!s>5lO2Q3m!s>5oO2Q3p!s>5rO2Q3s!s>5uO2Q3v!s>5xO2Q3y!s>5{O2Q3|!s>5~O2Q40!s>4!z<$43!s>55O2Q46!#6}$!#6c+wQ1;fH!y`M!#Gu6HQ3GfD!wK13!wK%D!#6I33K!#AU;4!w]<4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:2FQ3;!wWJ!vx,L!vx<5!vx<5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx;HQ1;fL!{WK!#K-17!#>C3!tC08!w,<8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,;JQ1;fOf1O2S48!w0H!s}/9!vg<9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg;LQ!#v=1!v^8!zf2;!v^<<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^;NQ!#vR1!v^9!sr/=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB;P!#d/9O!yx=?!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB;R!#d=9!y\<A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$;T!#e>7!yB>C!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$;U!#fB7!y$<E!uf:E!uf:E!uf:E!uf:E!uf:E!uf:E!uf:E!uf;V!#ga5!xf>G!uf:H!uf:H!uf:H!uf:H!uf:H!uf:H!uf:H!uf;W!#i$5!xL<I!uL:I!uL:I!uL:I!uL:I!uL:I!uL:I!uL:3;!#jl3!x2>K!uL:L!uL:L!uL:L!uL:L!uL:L!uL:L!wr;|!#lX3!wp<M!u2:M!u2:M!u2:M!u2:M!u2:M!u2:48Q!$+'10!wV<O!u2:P!u2:P!u2:P!u2:P!u2:P!yd;JQ!$,D10!w<:Q!tp:Q!tp:Q!tp:Q!tp:Q!tp;0Q!$-B10!vz:S!tp:T!tp:T!tp:T!tp:T!tp:1;fVf1O2Q!$/O10!vf8U!t\:U!t\:U!t\:U!vN;2Q1;fl!#S$:!vR2W!t\:X!t\:X!t\:X!v:=Z!v:$1;fo!#P]$!|98!ss0Y!tK:Y!tK:Y!v%;4Q1;fp!v%9!v#2[!tB:\!tB:\!ug=^!ug's!ug%!|n6!sq0]!t1:]!uM;6Q1;ft!uM7!uK2_!t$:`!u3=b!u3'w!u3%!#]]3!so0a!tq;8Q1;fx!tq5!to2c!tW=f!tW'{!tW%!~b2g041lS4=Q1\Q2AfeQ4=!$1[3!$vG+f!#cU$!%%s7f!#[[8qQ24!uD'<!$l85!$}~%!$1M$fvg03@oS4>!tJ5e!tJ%v!tJ$S4?!tM2e!#tG44@!tP4:!tP4S4AQ1`Q!%&x1v!$+'$!$'~%Q!%&s1!%&P$!%&<$2!s8%:Q!%%g'!#:2&:Q!%%;-x!%%;3!tN$!%%6&v!%%6$S4B!#5D&S4CO2S4DO2g042FS4E!v/1p+029Q1|p+025!v3&FQ4?p+021Q!sT%4F!sT-1\Q2zp+01X!sT&G!sT%1T!sT'G!w3+zQ3G!w1&Q4?frfaO6O6O6Q4>Q4@Q4Df]!s1$AQ4C!w$'sf1Q!#z_$rQ2kQ1r!$[A$!#{%&2!sC$!%+}$r!s=,4!s=-!x:'kf5O2S4H!#rd,f5O2O3i2:1E!vV$:f1!sj,3!sj$S4IQ2lO3g04N`!s~$f0!s4$PES4JQ1q!t:%!s8$\S4K!sf$qQ3gf5O3Q!sH%5g02Y2S4L!uK$0Q!s/%3i!s/'l!s/'o!s/'r!s/'u!s/'x!s/'{!s/'~!s/&42!s/'5Q2[Q1qO1S4MO3S4NO3S4OO3S4PO3S4QO3S4RO3S4SO3S4TO3S4UO3S4VO3S4WO3S4X!vO/lf6O!#v2-f6O2S4YO3!#3'%!u\$6O3g027gS4Z!s8%!|%049!|%$i2;2H!%8I$;!}J$0!w,+Q3gQ!%4S'g02<8S4[Q1:!}N$!tW$0Q1:f0!#x|/gO2S4\O3i2<1b!sw$<g04Q6S4]!tD$\!sd$p+02LO4Q1;fn!sZ$fbO6!sT$;f7f0f6O7i2=1H!s9$=f0O1!wv&6Q!v#$!x;+20f7!x;+7Q4W!vD/nf8!vD18O2!vA-20f8O3Q!v<%20!v<01;fq!#6G$!#3E$!v<620!v<,Q!v7$!#4;+!v<:20O2S4^O3!v7%Q!v2&^!s_,p+02M!v7%p!sU$fh!v7+9f0f8O7!v248!um%!{G,if9!v2+9Q4V!v2/pf:!v21:!v203if:!v2+3i!yH1:!v+>3i!v+,f!xg%;f;f0f:!u$6:!tc%!u$,lf;!u$+;Q4U!u$/rf<!u$1<!u$1lf<!u$,l!x43u!x4B3l!u--`!u-&=f0f<!u-6<!ti%!u-,of=!u-+=Q4T!u-/tf>!u-1>!u-1of>!u-,o!w01;!u$?o!u$-^!u$&?f0f>!u$6>!tc%!u$,rf?!u$+?Q4S!u$/vf@!u$1@!u$1rf@!u$,r!w03y!w0Cr!u--\!u-&Af0f@!u-6@!ti%!u-,ufA!u-+AQ4R!u-/xfB!u-1B!u-1ufB!u-,u!w01<!u$?u!u$-Z!u$&Cf0fB!u$6B!tc%!u$,xfC!u$+CQ4Q!u$/zfD!u$1D!u$1xfD!u$,x!w03}!w0Cx!u--X!u-&Ef0fD!u-6D!ti%!u-,{fE!u-+EQ4P!u-/|fF!u-1F!u-1{fF!u-,{!u-2p+01@!u1C{!u1-V!u1&Gf0fF!u16F!tl%!u1,~fG!u1+GQ4O!u1/~fH!u11H!u11~fH!u1,~!u16B!u1C~!u1-T!u1&If0fH!u16H!tl%!u1+42fI!u1+IQ4N!u1-p+01AfJ!u41J!u4042fJ!u4+42!u46D!u4B42!u4-!%OK$;fKf0fJ!u46J!to%!u4,5fK!u4+KQ4M!u42CfL!u41L!u415fL!u4,5!u46F!u4C5!u4-P!u4&Mf0fL!u46L!to$g03<8!t30Ef!$JH0fN!tt%n010!s#%!sq,n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sFF212:!sL$!#B>$rQ4I!#Eu%4QRf4Q23Q3cf3f0O5!y4+f4g02XU!ym$3Q3cO3S4_O!#C?0!|s&5O2S4`!s8$0!#CD$4Y!#C4&S4a!sT0b!sT%bQ!s>12?f5O2Q4ap+01ff5g043SS4cf5Q1tQ4_Q2mf0O!sI$b!z4%5Q!sD$2x!sD/O6Q4`fo!sC'3E!sC3Hf6f5f1O2O6i2>4Hbig!v=$>!v=%n0112<00020101f0O1!v['212<!sJ$!|T+!#RlB3@O!%UZ%eJS4d!$i5&!$W|+fvO4!sG%f[S4efv!$en+RO2S4fQ1R!#S'$4e!t'%g00DBS4g!s<,g00G8S4hp,1pO1g00HFS4iQ1D!%$o,2S4j!sX0J0S4k!sX%Q!sA2LIS4l!sA'!sn%U!sn-m!sS0NdS4n!tH+P0S4oO3Q!#TJ+!#_S+!vH2w!#V6]wO!#V66y!#V6@w!%XF0fn!t`3x!x&8Q!w}8y!%Hm$4efyQ!wk1yp,1SQ!wf-yQ!wa'!w//yQ!wE7yQ!w@,m!s</!w%&Q!v|$!v+2y!v+8{!v+Ay!v+1!wm,!ue8z!ue+z!ue2z!ue3z!ue8z!ue8z!ue8z!ueAz!ue8|!ueAz!ue5Q!zR5{!zR^{!te8}!teA{!zR20!wE9|!wE+}!wE2}!wE3}!wE8}!wE8}!wE8}!wEA}!u^7!#Ew&!ua>}!wH94ef~!uJ2~!uJ3~!uJ8~!uJ8~!uJ8~!uJA~!uJ;A!uJA~!uJ3Q!yj4!v8$!ym]!se$!tl;B!tl@!sa%!yv4e!uN$!w91!ss$!w<2!s:$!w?7!s?&k!s?;!wE5!s?&!wH>!sH$!u];D!u]DB!wN7!tF%C!uM6C!uM;C!uM;C!uM;C!uMDC!uM;E!uMDC!uM1Q!ys8D!ysaD!tm;F!tmDD!ys:E!w96F!w9;F!w9;F!w9;F!w9DF!uJ;H!uJDF!w95!tD%G!u7;G!u7;G!u7;G!u7DG!u7;I!u7DG!u7/Q!yH8H!yHaH!tk;J!tkDH!yH:I!v{;J!v{;J!v{;J!v{DJ!u6;L!u6DJ!v{3!tB%K!tt;K!tt;K!ttDK!tt;M!ttDK!tt,!xo9L!xoaL!ti;N!tiDL!xo:M!v`;N!v`;N!v`DN!tu;P!tuDN!v`1!t@%O!tY;O!tYDO!tY;Q!tYDO!tY'!x99P!x9aP!tg;R!tgDP!x9:Q!vE;R!vEDR!t\;T!t\DR!vE/!t>%S!t>DS!t>;U!t>DS!t>%!w[9T!w[aT!te;V!teDT!w[:U!v&DV!tC;X!tCDV!v&-!s{1W!s{;Y!s{DWO1!v};X!v}aX!tc;Z!tcDX!v}4!t&2Y!t&;\!t&DZ!ug'!sc5]!scD[O1!vJ9\!vJa\!uF;^!taD\!vJ4!sl5_!slD^O1Q4>!uO6_p!#ZK3S4p!t{$!%_R83@O3S4!%#L$!%`/%3@O2S4r!s9$JQ3@O1S4s!u|6_O3S4t!v#9a!u9:S4u!u<,_O1O2S4vO2S4wO2S4xO2S4yO2S4zfUQ4>Q4qQ4yg04S9Q2sp+020O2!s>$rQ4xg02<VS4{g01LdS4|!%Hm$4}g00j9!s3&~O2S5!#f5$!uG%0Q2Zg00SVS51!s1%g<S52!sU%53O2S54Q4jO3S55!sW+Q!sR'm:S56!sR$O2!%cn/57!sS414lS58!sS+U!sS-!yj$10g01a9S5:g00ULS5;g00VkS5<!sZ%1Q5;Q5<!s]'1S5=O3S5>!u=-1RdS5?!sU$Q5?!t/-@!t\,1T!sF%!t|0A!sC'U!sC&!tl/BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5H!u_2Q52Q1rg003nS5If1Q1rQ5IQ4{Q4}Q2og01?MS5!%fE%5KQ1W!v1&S5LO2S5Mg02=3S5Ng02>XS5OQ2sg02@9S5P!t,$3Q5Lg02ARS5QQ1rQ2ZQ4{g04TcS5RQ2nQ4~Q!sq%SO2Q5RQ5S!#po'20001S5TO1S5UQ1ZO5S5VO2Q2oQ5LQ5TO2O2S5W!u&2!sB$RO2S5XO2S5YQ5NQ!tf$Q!ta+4}Q!t\-!tT&4}O2S5ZQ2nQ5X!s4&[O2Q5ZQ5[!tb-101S5\O1S5]!tb&^O2S5_Q2oQ4|Q5_O1Q5\!tj%`Q2s!sa3a!s73b!sK6c!z5$!#De&!ww06Q!sD&!y&-!sK48!sK+U!sK35:!zY%!sH%1Q5=!sf0?!s>$!zO/!zL0!sC$!tH0!zI'!s@%!t=,!#6#-i2?3HK2pB112?f0Q5M!~3&!zO:Q!zJ$5WQ!vL5d!v8@d!v8Gd!v8Dd!v8:d!v8?d!v8<d!v8=!v1+4[!t3$4!s+$!v4,f!#J[%5G!sR'i2@1zpB012@S5eQ5Hg04VBS5fQ55Q5GQ5H!s/'fQ57Q5F!s8$!s/%fQ59Q5E!s8$!s/%fQ5>Q5D!s8$!s/%fQ5@Q5C!s8$!s/%fQ5AQ5B!s8$AQ5Bg04V_Q1VQ1Zg00RKp,2zp!~s%g!w31=O2Q1ZO3S5h!sd$gQ4>!tl%f<!s1$7Q5Ff:!s1$9Q5Ef8!s1$>Q5Df6!s1$@Q5Cf4!s1$AQ5Bf2f1O4!s$,S5ii2A2H!#}m$AQ5hQ5i!s2%p,4HINPO6i2B2H8!s;$Bi2C2H!$;H$Cf0O5!sQ%i2D2H!s2%D!s<+Ci2E2H4!s2$E!s<+Di2F2H!#z9$F!s<+Ei2G2H!#xh$G!s<+F!s+$=!s6+?S5j!v8'VO2g04W;S5k!s6$3Q5LQ!#5<%O6!{~95W!{b@W!{bGW!{bDW!{b:W!{b?W!{b<W!{bCeQ5Y!~lH!#6K6l!v0@l!v0Gl!v0Dl!v0:l!v0?l!v0<l!~lO5eQ!yK,^O2Q!yF+4}Q!#9x%!yF<`!v<@`!v<G`!v<D`!v<:`!v<?`!v<<`!yFFj!$$]%1!xu%!$$S$!s:7!sQ:!z#>Q50Q!#=$7m!vj@m!vjGm!vjDm!vj:m!vj?m!vj<m!vjE2uQ4!$Nn$?ep+024!#Kb$4sQ4wg04XX!#E9%!t?&g04ZBS5n!#Jw$5oQ5n!#DJ%pO3S5q!u&'!#K@%5rQ5KO3S5s!#Om$5qQ5s!ss$YQ2nQ5rg00A^Q1D!%T[,=Q!&f}&!#9I$tO2S5uQ5oO2Q1VQ5oQ5tO!#N;$!su%!|:&p!ul$!t%$5u!$V:$Vf0!sS&!#;v$!sQ'K!sQ,2n!sJ&Q5p!t/&p!sZ0!$X^$5rf0O6Q5of1O6i2H2E!sE%Hi2I2E!&3{$If1f0O2n21!$3r$1012!yZ&i2J1a!z:$JQ4se!w$$tQ4vf5!s1$!#Ml0!sm$!#;&,Q1`Q4pQ4zO2eQ!#Ro7_!#RoN4w!xr'ei2K5Hrom!#:W$Ki2L4Hgr!s4%L!uD+0!uD3!#:u$i2M4Hag!sT%M!sT'01!sT;N3_!#<R%N!sSEO3_!#<i%O!sSEP3_!#<j%P!sSEQ3_H!x&%Q!sSER3_H!xK%R!sSES3_!#>W%S!sSET2_!$W5$T!sREU3Hz!uV%U!yy=!yF,i2V4Hfr!v]%Vi2W3C2!w?%W!xBEX3C2!s`%X!t:=!sS'Y3C2!tg%Y!sSEZ3C2!w?%Z!sSE[3C2!w?%[!sSE\3C2!s3%\!sSE]3C19!s3$]!sSE^3C1!#Dh$^!sSE_2C!t#%_!xAE`2C!s~%`!sREa2C!v%%a!sREb2C!w&%b!sREc4Hms!xZ%c!uTEd2R!sR%d!t$7123000i2e1epB212ei2f4Hf!#3R%fi2g2B!tg%g!se+!zB<h4HRI!s`%h!tgEi4Hms!sT%i!sTEj2!#5D%j!u==!sR'k2R!sR%k!sR?!ud%l4Hfr!uX%li2m3HL!s3%m!ueEn3H!v:&n!u6+!sS<o3HW!sS%o!ucC!s+$?!v1Ep4HRI!sz%p!sTEq4Hms!sT%q!sTEr2m!sR%r!w5Es2R!sR%s!w5Et4Hfr!{|%ti2u3A1!sm%u!w5Ev3HL!s`%v!t67!sS1w3HK!sS%w!sSEx4HRI!sT%x!sTEy4Hms!sT%y!x9H1!vaEz2R!sx%z!vaE{5Vlook!s5${i2|5H!s5+|i2}2HW!s2$}i2~3HBS!s}$~i303H!w2%30i312!#<:$31i322!#;q$32o").
Qed.

End Walk.
End FXG.
