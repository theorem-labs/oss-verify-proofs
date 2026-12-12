                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
(*         (E16 raw deflate,           ): fill_window_correct at wrap 0 or 1 ([rb_wrap], FillWin6uB.rb_run's split). *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uD () := KReplay.lz_vm "#%E4C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U:FillWin6uA2RI!txg!sw&Model5fw_wf!tpX!ux@9ds_w_size!t$s<ds_hash!t'[!vw74CSTL!srj5LREGSC9!ssT2E1!sm'Mem5fp_sp!tb_6Segs6u8s6u_segs!}m>Z02!|325Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!u{d4fp_S!u-@1!tO=add!tOY8DSLayout8dsl_SIZE!u?hW!vf>t!txcp_window!v,=mul!zShPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zvk5fp_IN!t]b5zp_in!#8Ve6ZIface7arr_lenI!~w?!#:ps8cs_input!t#s7ds!xc%!#=qq6wf_wsr!xrhwf!tlwhsr!s}s5wf_ni!wis:cs_next!{,i!u#4a!u#t;cs_avail!u$v8wf_inle!v%xws!#?o72eq!~0i!t>4l!wAs9ds!#<z&!~/xz!u#s>!u#+!#H~k!w+3pl!#63vprev!{Cwwmask!y,x_!t$$!#C%;sub!wDwhs!s|x!xBxhead!xBwh!xBw!#QA'!t'k!u+/9!x$$hif!#?Ws=!#SH'!t+k!#4T2ins!|Nwinser!v,t;!#B^$star!v't7wf_loo!z8xlooka!|>w5wf_sl!s|wm!y,t>ds_match_!x-x5wf_ih!u's8!{2%_h!#7>ww!#36wigh_wate!#I$wt!#G#wtota!#G#v7wf_wrap!u&s7ds!s~%8!s~UPropExec4getrK!#j2C!#kG,!#H4,4True01!#P@YSymEx2Expr2zw!#`C?3!#IZ9x00I!urU6CatSim6msteps00!v]`mks!#3KV!#eK27s6u_ro!#U&f9!y9&Lz@fill!#Hy&high!#o?;4bool00!x7Y9!x7%Tac6reg_inC<!v-]!#j7+D3FXG4Walk6x_clobK!u4A2!vZf!#[w%3arrC!z177f_equal!t9m4par!#Yid3z!zDa!#nM,3FRM!t^Y6MemRel6mapped!sj`9!s7$_ou!uLk2LF!x?83notK!#x=B2!#e{a>dsl!#;W-!tW75proj1!t7b;dsl_scalars!sqg!#3A$A!sqb9dsl_prev!sohheadA!#h/a;z!vFd!sq'9zsl!#fe%!{W_4cell!zG<3nat!$$m-!sE7!yRc?!x_,!#Zu$!zd76eq_in!#u}b<!ze$!#MX&!sra=dsl!#LH,!ssa:!uz,!uu88!uu%_r!#Z1<ltb!#Kysset!#Gvq!t,/:set!#b_l!#:u%8arr_fil!#;pm6wrap32!wA<8ltb_spec!#@t;8BoolSpec!$$1=>pow_pos_nonnegI!#Fu<!sj=:pow!sf&!#@B<list01I4!sj&9micromega:ZM!s1';!t#%!vU$!$3]=!sr%0K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula08!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE4!sIE!slF2!sIE3K!w'A!uIJ1!x9<8B!v_&!sH6!{H-CZ!sT$Checker_sound!#Py72eq!#Q;3!#Ix21!t:A=!t:0!sR6!{X&4fi!tS/5Lists7ListDef6Forall02I!#>,X!#MB$8sidecond!#N2Z!sn+c_deno!#<4Y!#Nx+3mkEC!#?F;app!#4wA2!tOc6NoVal!#BlY!#Lx-fam!v'dF0'K!xMi5!snY!#Xj,4e!~1%!sni3!uNj1K!$I6?5Instr;branch_!sX$6!sXT5!sXT1!vDj!snk;!snj4!#Jz_<cell_read_at!#@C;6modulo!sF=of_n!sf>9mod_small!#6X5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#IP8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#O]?!#BzF5!#=cH3!#>uD7!#dZ^3rdnC!{wc2ed!#ZNC1!$V[:?!s<26BvBase=bytes_le_to_ZK!#?'?!#Ha/3!vwD5Psatz!#Bp7!s{;2!s{K6!s{N!#CV6!#IW+!#GYF!ubL5!sOK7!tDF7!#N?75Fals!#N@>=mod_pos_bound!|u69SatDivModCZ_mod!#Nm%!#Nt3!#D'81!#C;_9scs!#C<h=!t^%_of_rev!#G^73and!t~[!t7,7pins_ok!#NY<prod00I!#;6h0K!t6A!#sxevv!v2c8vb_goal!$$1f;Lmatch!$3D%b_range!s~r2wb!txsp!txzpb!xOd3vf!{\d8f!xP'!|Mcrg!so$!#PB_6region00K!slg!#4q`7flat_ok!#PA<s!#gLZ!tv'sok!t/@fs!#6=c8!w]&!xNd;symex!#Wd$!#w,jfwC!tec4RVal!yD`9sym!$mj%1!z{asentry!#8pZ!t]5!#Y-`3run!xcd!uH$!t]%!ze<6length!$\$=N00C!$0M?;bv_unsigned!sPA5bv_eq!~7aregs_ok!}rb_reg!#64dchang!$#0Z!sn-sr_pins!uJ`5sr_i!#5%ainv!vyc4s_pc!sh`9mem!#ET^!v-+_log!zNA4BvWf!#vG;tra!wZb6sr_get!$35r5xmem1C3!uQ%7tactics<!$1q%_help!#hq9x01C!$9F[<!$9F$!v6_!{Z,:!$6H$_!$U8h!#w$%9!#w$$_id!#]ni8!snj=!#Oo;4lxo!$0?=!#yD<6ltb_ge!sFAl!z:y2!#?&jBSI!y_Y!$so1!$P`v=MIN_LOOKAHEAD!vfs7pro_ru!$?1s8pro_clob!wi_8Callee6u6c!sr[!$C;<;!$C;,!uttloop!vu$!u$o!$E=/loop!u,s9body!w0%!v/sexit!y~w7epi!z~xrestored!t#s>!#9g%true_In!#_Y'!#_#$4List2In!$NF8or00!$8};sym!tzs@!tz&app_false!t/sC!$MO2!$zni!$Zr/WIN_INIT!$K/8and_ind!vu9or!sB$!#>Wk<!%%W%!$7X$!vk~!vk%b!$`dwblock!$`d$".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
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
  ltac2:(KReplay.run1z (kr_t_FillWin6uD ()) [] "#<|pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1000S1Ag003nS1Bg005NS1Cp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006Xg0080S1D!sQ$O1g009JS1E!s5&f1O3g00:gS1F!s9$f2O2g00<3S1G!t>-2dsf5O4g00=@g00>GS1Hg00?SS1I!v&11!v?71!s/11!vQ+JO1S1K!s2%LO1!s$'S1MO1S1N!s8,!s<%OQ!t=61Q!sO5PQ!tf91Q1M!sR1O1S1Q!sT78!sJ1R!wJB3HFWO<g00@1S1Sg00@LS1TQ1R!sT$O2S1UQ1T!s3$g00@hS1V!tD'!v&&W!s6$1!s%1!sB&XO1S1Y!s2%ZO1S1[O2S1\O2S1]!ww$AEQ1HQ1OQ1PQ1QQ!t}JQ1SQ1Tg00BKS1^p,1SO2S1_!s:&iS1`p,!uC$CFS1aO2Q1\O!y7%DN!t>Zg00ETS1bQ1^g00F0S1cp,1pO1O2S1dQ1TQ1`Q!s:'g00G8S1eQ1WQ!{%+O2S1f!tZ&S1g!t]$GU!uu]!tX%H\S1h!tX,i!tX'!s:&Q!tA+!t>$Ib!t>cJiS1j!t>,k!t>'!s:&Q!uk&E!uk-l!tP/Ko!tPcM8S1m!tP,n!tP'm!wB+N>S1o!tC/OF!tCcPMS!sI&!tD%qQ1b!tD$!s;'g00QRS1rg00RdS1sg00SBS1tg00T[S1u!v-'1S1vO2S1w!xx+x!tq$V3!y@,!v],!s,$g00WJ!u7WS1yO4!u<'!#30-:!tW%zO1S1{O1S1|!ze1}!sX$!t],!#3l1!s%%{!#3m-~O1S20O1S21O2S2!w=%XQ!uJ<Q!ti23!sH/O2S23!s@$E!tQ1!t0%4O1S25O2S26!t5$YhS27!t8C!x6&[>S28Q!wU/29!sk$\YS2:!t}I^g00]oS2;!sn1<O2Q1bQ2<Q1VQ!#5l%9O1S2=O2S2>!zI&_KS2?!t{F`Q29Q!sz%w!s_$`d!s\7f@f>O4g00b:S2@Q1sQ1Df@O1!x>-3g00bT!sc8Af?O4Q!s^&rQ!zt$cjS2AfAO1O2Q1f!sd$eD!sd8Bf@!sd'g00f[S2BfB!#3y$3g00h!vm8fCfA!tB4iPS2CfC!tB%!u/0jh!sk8DfB!tI-lAfD!}8$m[S2D!zw23O1O2!sr$n8!sr8EfC!t_,EfE!zH03g00oN!s^8FfD!u?310dS2EfF!u?%!sk/12<!sk8GfE!u?,13UfGO1Q2D!{`2!u:+152!sm8HfF!z^016LS2FfH!tW%bQ!s2%Q2=!zD%17j!sm8IfG!sm19AS2GfI!sm%TQ!s2%g01:[S2H!s>%!sv$<!}68fJfH!}2,1=OS2IfJO1!sY$>l!sY8KfI!{h,HfKO1Q2IfK!zM'2g01@B!s`8LfJ!u31AXS2JfL!uz+!s2$Q!}@'1C!u&9MfK!sm1DMS2KfM!sm+!s2$!sm,Ef!sm8NfL!sm1G<S2LfN!sm+!s2$!#31,:O1S2MO2S2NO2O2Q!#5%8fOfM!vq'Q28Q1ufOO1!s{$!#4m8fPfN!tW-Q2;Q1ufP!#4a$O!tZ&O!uE&Q!#4I8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1t!s:-!v@$HZ!s{8RfP!v@1J0Q1ufR!ti%P!ti&PQ!v-%g01KL!sn8SfQ!sn1LdS2QfS!zs+!s2$Q1WO2O2fPQ!#J?3V!se%2@Q1<g01N<S2RfWg01O=S2SQ15!wf$8O1S2Tg01O`S2UO3S2V!td$P<S2Wp,1SO1O3!sn+Q2RfWQ!sd&WQ!sW%XO2Q2WQ2D!tK$!#<E3JO1S2YO1S2Z!#<E%2[O2S2\O1S2]!t';I!#Io&7O1S2^!s^%_!t@&`!t@%!#G6$!t?-1!#Jw,!s8/4O1S2aO1S2bO1S2cO!#K8/O1S2dO2O1S2e!t]>1Q!tU'f!tU&g!tU&!x+'O1S2h!uGA2!t[&i!sT%j!sp&k!sp&I!#K+,2lO1S2m!t`AiO1S2nO1S2o!sq&p!wT&=O1S2q!t\@!v1%rO1S2s!sd&t!tW&WO1S2u!sd=!vg%v!s\&w!u50!w=%9O1S2x!v~'yO1S2z!sv>ZO1S2{!sv&|!xN'!vz,g01Q@!t&&!s},}!w}%~O3!v@<YO1S30O1S31!t+%32!t|,!w0%33O3O2!s$1g01Q^S34Q1=Q1=Q34Q1A!s%$Sg01R8S35Q1Hg01S;S36p,2fxfZ!tG$;!zN41!zW4!s+/XO1S37O1S3!#V{$39!s,%:O!zc2O1S3;!u9&<fYg01T<S3=O5Q!tO'1!tO42!tX-!s2-!t2%!sy%>!t23?!t2&@f0Q3=O5S3A!w~%!#XGU0g01UGS3BfXO1O;!xl01Q!#3@$]O3S3CQ16Q15O1S3DQ2@g01VeS3Eg01WES3F!so$XLS3G!w`$YcS3HO3S3I!su,3f1O2S3JQ2Rf\!s2%KO3!#Zb$i201rpB1120!xL%i212m'pB0121O2i221R!s3$2O2f0!sz,YQ2V!yC$!#5_7Z!u7,!s>3`O2Q!#3S3ZQ!#38$h!s>5!~^$m!s>5!~'$q!s>5!}]$u!s>5!}?$z!s>5!|_$!|40ZQ!{n$!{a7!sc0[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;Q!~77Q!~2$!|\+^Q3<f]!{i$Q!{i_Q3Bf\!{d'3CQ3DQ!zv+!zm%`f1O2!zj'!ze/!z_'!zZ7]!w_:^!w_:^!w_:^!w_:^!w_:^!w_:^!w_:^!w_7^!w_<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!yxGbQ3<fa!yxi`!yx@d!yxWa!wE:b!wE:b!wE:b!wE:b!wE:b!wE:b!wE7b!wE:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!yDGfQ3<fe!yDid!yD@h!yDWe!w':f!w':f!w':f!w':f!w':f!w'7f!w'8!s]/g!te:g!te:g!te:g!te:g!te7g!te5!xhGjQ3<fi!xhih!xh@l!xhWi!vi:j!vi:j!vi:j!vi:j!vi7j!vi6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!x4GnQ3<fm!x4il!x4@p!x4Wm!vO:n!vO:n!vO:n!vO7n!vO4!sY/o!t1:o!t1:o!t17o!t11!wXGrQ3<fq!wXip!wX@t!wXWq!v5:r!v5:r!v57r!v52!sW/s!so:s!so7s!so/!v|GvQ3<fu!v|it!v|@x!v|Wu!us:v!us7v!us0!sU/w!sU7w!sU,!vHGzQ3<fy!vHix!vH@|!vHWy!uY7z!uY,fvQ!$-,&y!v<,!#mT%Q2Afz!#i]&3!sC4C!sC'!#_&'!sJ5E!sJ'E!sJ2g01ZCS3L!#es%zO1O1Q1v!si/2QfzO1Q2Q!t,7D!sB$!tI/!s?&!t@$!t>/O!#?'+!x>Ep+01@Q3<f~!xAi}!xA?p+01B!xDR!wa-|!wa?}!waF}!wa9Q!w\+}!w\9}!w\>}!w\;}!w\<!u35~!u3F~!u3C~!u39~!u3>~!u3;~!u39!ygJDQ3<p+01C!yjh!yL$!ymCF!ym[Cp+01A!wFE!tT'!wI?!sJ'!wL5!s@&!wO;!sE'!wR7!sB+!wU6!tt8C!ttFC!tt<C!ttAC!tt>C!tt7!yIJH!yI&G!yIlF!yICJ!yI[!uc$E!w+FF!w+<F!w+AF!w+>F!w+8!tK5G!tK<G!tKAG!tK>G!tK5!xOJL!xO&K!xOlJ!xOCN!xOQ!v[/I!v[<J!v[AJ!v[>J!v[6!t+2K!t+AK!t+>K!t+3!w_JP!w_&O!w_lN!w_CR!}0T!v<%M!v<AN!v<>N!v<4!sc2O!sc>O!sc1!vwJT!vw&S!vwlR!vwCV!#5%T!us$Q!us>R!us1g01[Qg01[nQ1sO1Q!#5m&O1!|L,S!#wC$MQ1vf9O6!su'rQ1sQ3MO2Q1wO3!v9%!v+Up+01U!v~$!v&$g01]=S3!$J2/!v%$!sx%!ss'+01UO9!sV%^BS3O!t;&!t,/+01!$,^$g01_MS3P!s8$!$+Z+RO2S3QQ1R!x7%!sF&p,1SQ1a!s:0!$Jd'!#F+'!s?+h!s?;!$HL'l!s?2m!s?'o!s?$g01`QS3Rg01aX!vU3dsO4S3S!vr&!uG$!z3%<g01bbS3T!wS$@!sG%f0O1g01c;S3UQ1?O1S3VO3O1S3WQ!sP++01Xf1O1Q!sB%!#zC&31x!yw$3!w\,V!$35$!s$1!|;JZ!|;&Y!|;lX!|;C\!|;N!yv5X!yv4W!yv$Q!yq;Y!$4Q$!xE%YQ!y_4Y!y_6Y!y_;Y!y_;Y!y_;Y!y_4Q3RQ!yA/Y!yA'Q!xm2[!xm4!xh3Y!xh8!v'>Z!v'/Z!v'5Z!v'6Z!v';Z!v';Z!v';Z!v'DZ!v';\!v'DZ!v'5!{kJ^!{k&]!{kl\!{kC!#}eN!x;;\!x;/]!x;5]!x;6]!x;;]!x;;]!x;;]!x;D]!x;;_!x;D]!x;6!tH+^!ub5^!ub6^!ub;^!ub;^!ub;^!ubD^!ub;`!ubD^!ub3!zuJb!zu&a!zul`!zuC!#~bN!vX%`!wr5a!wr6a!wr;a!wr;a!wr;a!wrDa!wr;c!wrDa!wr4!tF+b!uM6b!uM;b!uM;b!uM;b!uMDb!uM;d!uMDb!uM1!z?Jf!z?&e!z?ld!z?Ch!z?Td!w]6e!w];e!w];e!w];e!w]De!w];g!w]De!w]1g01c]!#AG2f!#AG'+01eg01dkS3Xg01eFS3Y!sTAO8!#FW$fQS3ZQ1H!sH'!sD&!#Hb%g\S3[!sD<heS3\!sD<inS3]!sD'!vI+!x{&1S!#L#%eO1O6g01k9S3^!sr,2zp!sG-4!u}'f=O3O9g01lBS3_!t',!$Nh2!$Er0!$NP$S3`O1S3a!$Ec-bO2S3cg01mDS3dQ!s%7g01mcS3e!sW%fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lQ2L!u&'5g01nB!wK3g!wK/fQ3XQ!wo5!sJ1!wo$Q!wj+g!s?,!#>A$[!s?;\!s?;!w['g!w[<fO1O6Q!wV+g!wV/f!wV0>O3O9Q!wQ+g!wQ2L!vT%mO2S3nQ3lQ2B!sj'5g01oQS3oQ1s!s=&gO1Q1s!st,iQ!s[$f0O5i241z!~?$4f0Q1fp+01TO6!sR,h!sR%Q1f!t$%m!vt3i!vt/h!w@9!sJ1!w@2i!s?,!w@1!s?4\!s?;!w@'i!w@<h!w@1i!w@/h!w@0@!w@1i!$WU62n!{Q,pO2S3qQ3hQ2H!st'5g0219!u|3j!u|/i!vH9!sJ1!vH2j!s?,!vH1!s?4\!s?;!vH'j!vH<i!vH1j!vH/i!vH0A!vH1j!vH8r!vH,rO2S3s!vH$I!st'5g022F!u|3k!u|/j!vH9!sJ1!vH2k!s?,!vH1!s?4\!s?;!vH'k!vH<j!vH1k!vH/j!vH0B!vH1k!vH'2[O2S3t!|n$!$}W&5g023PS3uQ1sQ1f!}o$!#>yF20!#>y%o!#>yfEQ1Bg023nS3v!#6{%nO1f2O2!sB%Q!s=/!$j<$!s3'!xK%nO1O2S3wO2g024KS3xg025jS3y!sD$g027ES3zQ1sQ2A!sa'3wg028XS3{!t4$sQ3vQ!$b1+!$YQ%S3|Q2Df2Q3wO2S3}O2Q3|Q3}n010!s#$20000S3~O1Q1^O5O2Q1`Q3wQ3~O!u6=3wQ3|O2S40O2Q3xQ!tv&Q!tq3!s[,!ts/!t^$!sA+O2S41Q2DQ40!s;12O2Q41Q42!tz243!tz+S44!vm$LQ44O1Q43O2O2!si$!sZ-100!s401!sG6!#C{?22!#C{J!#8j$g029iS45!uE&k!#CS$2g02:KS46!$mY$!s@/Q1TQ1f!s;,O2!w8,!sJ'O3!s:,l!s^'3EQ!sv/m!sv7m!sv%!{|H3!{|%22!{|,S47!|#af3!y[221!{k-!s3$!{k$21!xe%8!yi-21!yi/!sR$48!yb0!{E$Q1fQ48O2S49!{F%49!yJ3:!{F048Q4:!{F6!ti'48!{F&;!t[A!s[,!{F1!wD+!uK'<!{G$;!s;1=O2Q4<Q4=!t{3>!{G-?!{G'?O1Q4>!{G&21!{G?S4@!sJ6!{JA5!{J7S4A!{M7f1!z2,n!z2'!{V+o!#5:-o!#5:'o!uk%BO2!zr0oO1Q!s;$1TQ4B!s;,!{j/!sJ'!{j-20!y[/0!y[+0!#Kx$!|$2!yP&!t4&8!wM/!|$J7!|$&6!#8~jf3!yo,5!yo05!uP/5!uP+5!v^%C!{e:CO2S4D!{e&D!yh3E!{e1CQ4E!{e7!tI&4C!{e&F!{e/!tt5!s[,!{e;!u'&G!{e$F!s;1HO2Q4GQ4H!t{3I!{e-J!{e'JO1Q4I!{e'5!{e?!{OA9!#TpK!{L,22!wZ/2!wZ+2!u@%K!{e&!uo$!sM+3!sM+3!sM%LO2S4M!vy$!z[&!s4'1T!w}$M!{[%!s<&!{T&!s{14!s{+4!s{%N!xa$!{X/4D!s{0D!{JL;!{J&:!{J$S4O!#8O%P!{P]!yR'9!yR09!vl/9!uH+9!uH%Q!{H:QO2S4R!{H&R!yK3S!{H1QQ4S!xE$!xz@=f!t@$T!#5N4U!y$>!wX16!u6+6!u6%VO2S4W!xU&5!u7,!sX+7!sX+7!sX%XO2S4YO2S4Z!x2&3|Q4Y!#4]%Y!xN&v!s<'S4[O3S4\!v=0!t++8!t++8!t+%]O2S4^O2S4_!y;,!vb$O2S4`!t2$R!~O&a!v@$s!sz3;!sz+;!sz%bO2S4c!wl%f1!st$c!wX3dO3!vO%!tr5:!sv+:!sv%eO2S4fO2S4gg02:oS4hQ1WQ1[O2S4iQ1bQ1^Q1WO2S4j!%/4%1[O2!s?'\O2!x/+!tJ$k!sK'!sY$lg02;WS4mg02<3S4n!t&%f1O3pB0000i252Ha!xU$5S4oQ4lQ4m!si'!t'/!sF$pQ!tl%2=O2S4qQ!ta+2=!ta+2>!ta3r!s|&!tL%!z9$!tL&!tF's!tF02>O2S4t!tI1u!tI'MO2S4v!tI-M!tI,NO2S4w!tL1x!tL1M!tL5y!tL1!sk$z!tL1{Q1s!s%%g02<WS4|g02=7S4}O1g02=cS4~Q!s3&>CS50!sP%>aS51Q1sf2O2S52f1Q!s5%3O2S53O4S54g02??S55Q1s!sd$?]S56g02@AS57!s;'@lS58g02AKS59Q59g02AkS5:g02BKS5;Q!sQ&Q58Q!sG$Q!sB%oS5<!tX%CZS5=Q1s!{T%5>g02D=S5?g02DdS5@!sL%EGS5AQ1sQ!sR%!yZ$5Bg02EjS5C!s9$!u1$DO3S5Eg02FMS5F!sW$!sD%!%S#%2S5G!s9'1!s9+HO3S5IO3S5JO4g02G0S5KO7Q3UQ59O1Q56!u>7Q!uU9Q!uP$Q5JQ5?Q5>O4Q5KO7S5L!su,!s^Ag02GPS5M!sc,O8O8g02H7!s^,:O2S5Ng02HYf0f2g02IKS5OQ3Eg02IeS5PO2S5QQ2@!s9%JEf0f2O2Q5PO3dg02K!$2N$^f1O!x^$Ri264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!zj$9i2:4__x!#7=$:i2;4__x3!s4$;!z`+!#4#,eQ1Wf0O2S5SQ1`f1!zF%TO2S5U!|D%!sL+!wh$VQ1`f2!z]%!xj$X!#7$$!#5q+!sR$!sl$YQ1`f3f4O2S5ZO2S5[Q3|!#9E,!|L'9!s+$:!s+$;f0!#5T%BO1!#5h%!$I</f7f;O5S5\i2<7__arith!v#$<i2=7__sat26!s7$=i2>!s7&7!s7$>i2?!s7&8!s7$?i2@!s7&9!s7$@i2A!s7%30!s7$Ai2B!s7&1!s7$Bi2C1H!vn$Cf0O1Q1TQ4f!|B&]Q4iQ4kQ4oQ4pQ4qQ4rQ4sQ4uQ4vQ4xQ4yQ!#3-,Q4|!~o$Q!~w&Q54Q!~D&!{8EMQ5J!zS&Q5NQ5R!yD%!y8%!y/%!y#%!xw%!xo3!wu%5UQ5U!wW$!wKRO3!w9%!w-%!v{%!vp%!ve%!vZ%!vO%!vJ,i2D1bn200212D000010211000!s'$i2E2b!w<%E!s+$D!tt&4Y!#A$%4[!#=|$!#<;15^O3Q!#ht$4^Q!#]|K=!#CX%<!#T~,5_!#CUd;!#CU/;O1Q4bQ3{f2!#Bc0bf2!#BbD?!#Q/75`!#YV<S5aQ!#a$$!v&>!u]{f2!#Kb&5b!u[%Q4c!u\&!u'?g02KPS5cg02L1S5dg02M9S5e!#cl$29g02N?S5fp+02:g02OCS5g!#:-$O`S5hQ1sp,1SQ!s0$Q2\!s/&!#y>'!s5&h!s51j!s51m!s51!v$%!s6,!{a'!s6'E!s61!#Ly$8!s6,H!s62!#EL&Q4|!~6$O3!s$9g02P@S5i!s0$QGS5j!w%&8O1!$S,$!s0%C!s0'!$DP&2!%iX$4g02RLS5kO4S5lO3S5mg02SPS5ng02TXS5oQ!#vG9!s%UlO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69Q3bQ3lQ!uGA!sR%:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO4S6DQ5hQ5dQ5nQ69Q3mQ3lg02U`S6EQ5oQ!sZ%FQ6FO2S6GO4S6H!sX%g02VhS6IQ3Hg02X0S6JQ6CQ!sJ%K!s|1pQ3h!u6&!tI%LO1S6MO4S6N!sP1r!sP-!sK$OO1S6PO4S6Q!sP&!tA$Q!t<&EQ6PQ6MO2S6RO4S6S!su02[!vW&!v2%TO4S6U!sm/g02XbS6V!so$RQ6TO2S6WQ!sP%X!sP2YTS6YQ6Tg02ZFS6ZQ1^O1O4S6[!th1YQ6WQ!sE-\!sE,5PQ6Vg02[NS6]Q2Mg02\VS6^Q6GQ6RO2S6_O2S6`Q6ZQ3|O1S6aO4S6bQ4|Q5dO1O3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lg02]^S6m!#3j&Q3cQ!#~]&!|p%!s0'fB!#6P%!sB,!#<0'!s9%9O1f0O!#BD$4!#>BJ!#><31Q1sf1O2S6n!#>FIDQ5MQ5D!#>FGS6o!u,+f0!t}%1!s>$pf!#ms%2?O1O1!#=pLg02^hS6q!v7/!%ZV$eQ2Tg02_HS6r!#3+$6sO2S6tO2S6uO2g02_hS6v!s`-6ug02`KS6wQ1!%Z3'!sD'O2S6x!#\`+!sV%O2S6!$sv%!sC3!tU-Q2!zz$zO2S6{O2S6|!tM$a6S6}Q6xQ6y!s+$|g02a_S6~!s4$xQ5Op-0Q6xO2O3g02bES70Q!#Gc'1sf!#P&$3!s4%!#:&$bjQ1bf1f0O2O1i2F1y!sJ$F!sP%S71!yt7Q5O!yr0O2Q6uQ6{g02cHS72!tC'!s%/V!tO0!s19V!sS&!t,$g02cnS73!ty+dQS74Q1V!t|&4O2i2G1m!sc$Gi2H1n!s1$HS75!vh$W!tu&1WO2S76Q6tQ6zQ!tl9e!tlFe!tl/Q!tg'Q74Q1e!tb,!t]%!tX'7!x<%!vO'TO2S78Q6s!z&%e5S79g02eZS7:!t\,6rQ6r!tT:7:!sr&6rf0O!#?|&3S7;!~h$TQ78O<OBOBS7<O<O6!~8H!#W&$!z-$7=!#W&+6z!#W&'6{!#XM17>!#W#/6z!#W#37?!#W#/!sh0!sF$!#GO$!#3X1!#3N-6!#UW9f9S7A!#S[U!#UT$^O2S7Bg02f]S7C!#49+S7D!#4iD?g02gDS7E!s7$BQ1;O3S7F!si+GO7S7H!#T['7HO8!#59A7I!td$!#3E%f0O2S7JQ1bf0!#ZR$7K!#35$!sE%1O2S7L!}i$!%d{%!#QJ-S7M!#5n'AO1p+01bO2!#5sLi2I!#PG%!s[%Ii2J!s7&!#MS$JO4O3O6O8Q34Q4~!$[r$7NQ7NQ!$du%>Q7NO1S7Og02ggS7P!#:J%:!%]r$g02hgS7QQ!#G?$;Q5g!vh$!#G5~!#G5P9O!#G50!s6-!#iK&!#G5BQ5iO3Q!#G''9!#G''9!#G''9!#G'-!%^;$7RO4S7SQ5kO4S7TQ69O2S7UQ3bO2O1Q3lO4g02ikQ7N!y<%V!$ew&g02jMS7Wf0O1Q7QQ7TQ6CO2O3O2i2K2bs!z%$KO2eQ!#Kf+Q5lQ6DO4eS7XQ5cQ5dQ5mQ6HQ6kQ!#?H-!$:^%Q!%bv-!#S[,2S7Yf@Q!$1#-!#?L$7Y!#?E+S7Z!#?HZ!#?>K!#`>$DQ5DO3S7[Q5MQ5E!#?LG!u&,1`f0!vz%\Q5S!#?T&f0!uf-!#?QMS7]Q6qQ1f!#>6$7^Q6v!s4%Q!#>o-1fO2S7_Q1b!sQ,`O2S7aQ1SQ!s?,{O2S7bO2S7cQ6}Q7_Q7`!s+$bQ6~!s/$_!#>@%7_O2O3Q!#>;<71!wq$f!#;g&f!#=W&Q!#9'$S7d!wvH7=Q7>Q7?Q7@p-!t<'5hQ4}g02kJg02l6S7eQ1sQ3eO2S7fg02l_S7gg02mKS7!|f$7fQ!sJ&hO2S7!#PT$n4S7jO2O2S7k!sy%Q7gQ!sW&!sT%!vV$l!s:1dQ3e!zT%mQ7fO3S7nO3S7oQ7jO2S7p!yv'O3S7qO3!#FG+!u4$!s+02f2g02n`S7!$o=$O4S7sf2Q!s5-tf1!s5/u!#:YAQ!#:T]|O2S7vQ!#:O0wg02o>S7x!sf7f4O6S7yO7S7z!#h[B!tgW7BQ5?!#j,&8O2S7{!|}+!}`E7{Q5EO3Q7CQ!#<;+0Q1Z!wb%|!#i3&!#jf+!trZ7C!~f/!tg@EQ5?Q!#=c'O7S7}O8!#=WB!s+$:i2L4__p!#iG$LS7~!{v,!~G&|f0O2S80f2O2S81!s=$bQ1^!s6%!$7I$`f2Q5VO!&8\%83!#>8,Q5Y!#Bk$5Y!#>72!#ha6LS84f0Q22!$VW,!#4r&p+025p+02:O5!#4|L!s+$I!s+$!#>D/!#><-7OQ!#>/2Q7UQ3m!#:`'Q!#:T+Q!#:O0G!#:O$!#:I&S85!#:L3HO4S86e!#:L,KQ6j!#i6M!#Qu3!~H'!}}/87!}}C!#DTDQ!#sv%BQ5GO3S88!z?'!#q|H!si%!#:p$G!si$!#r&'!zKGS89!z:'bf0!yh&bf1!#om$!z-$:!#Dg0!yP%S8;!#;2-!#Sg+f@!#j[NQ1bQ7Q!wx$CO2S8<!s4'GO2S8=!#?m5KO4eS8>!xG-NQ6i!#?m/!$P2+!#QA$!s0'f?!#X7&!sB+!#X7+!#CG&!#?p,8?!yFH6oQ!#Vb$Hp!#VbTS8@Q6q!t`/!#U1,6rQ3hO1S8AO2S8BO2S8!vD$DQ6v!sY-8C!#>c/!s?+O2S8EQ1b!sQ0O2S8FO2S8GQ1SQ!sF3!tL/1I!&,3$8HO2S8IO2S8JO2S8!}$$LQ6}Q8EQ8F!s+$KQ6~!s/$E!#?>%8E!#?>D!wi6!#R[&!u9,Q8CQ8JQ!#V#^!#U:'76Q8BQ8I!#U/_!#TV'78Q8AQ8HQ79Q!#TAK;Q3hQ8H!u^&8HO2!#T1%8MO<O6S8N!z2=hQ1WQ!wO%O!#T$+8I!#T$'8J!#T$18P!#T$/8I!#T$38Q!#T$/!sh0!sF$R!{R/!#:H,!s%$!#BK8gO2S8S!s:'l!#B;$8TO3!#B8$8U!s^:iO2S8V!s:'i!s/%g02obS8W!s1$30K!tH$WO2S8XQ7mO3!t+&YO3O3S8Z!t1$!#C@+O3S8[!#C@>!s+$!#7w%f4!#c'%4O2S8\O4f4!#8:-]!s51^f!sw22!sF1_f4!t,5!sP%3!sP/!s$%S8`!#9A`!#LB'CQ1sQ2ZO2S8aO3S8bQ7C!#9Z,!sE%^O2S8cO3S8d!#DP&8e!$,]_!#Au$8a!su+f!#Dwy7C!u;'bO2S8g!t?+h!saA8g!#G8/O7S8i!tqZ!#Gk96O6S8j!tTBc!tT$=!u7$1O2S8k!u7+lO7S8m!#FCB!#\iG!#GO09O1O3S8n!uq-oO8S8pO8O8S8q!#>iH!s+$;i2M4__x4!s4$M!s+$L!~u3!#Ev$0f3O2S8r!#?;%TQ1^!|h%sQ1SQ8sQ1Tf4!#~d$S8tQ1Sf7!s9$!v6&uO2S8v!sQ'bf4!&EC%S8!$:=%S8x!#5C0y!$0B:!s+$M!#Fk$f0Q1}!#Z>%AO1Q2G!s0'!#@[,Hp!#^T+ep+0!$ku$gp+025O9!#=tL!s+$!#G/Yp!#G/$h!#G/>M!#G/2z!#Af3NO4S8{!#G/-QQ6h!#Af/!$gP+!#<{$!s0'f>!#Af&!sB+!#Af+!#]w&!#Af-|!#AfP!si$!#AfS}Q6q!t`-!#@`$~Q6v!s;0!#AH0!$FQ,90Q1b!sf39!s@$2Q1SQ!sF4JO2S93O2S94Q6}Q90Q91!s+$3Q6~!s/$0!#A&%90!#A&E!w,5!#A&&!ts,!#A&%!#>Q%95!vu<8OQ8PQ8QQ!#==O!#<R'!#=;-8YO3S96O3S97O3S98!#<81S99!#<6'!#:Jg8a!#_f$9:Q7CQ!#9~+9;!#7<CD!#7^Y!#8qH!#:b'O7S9<!t9+!#6+%9=!#6+N!#5|D3f0O2S9>Q5VO2S9?Q7L!#5u-5O2O2S9@Q!#5C19A!#5CM!#4}&!#5C8!#5a&!#5C~!#5CBr!#5CEP!#5C19B!#5C3QO4S9C!#5C-SQ6g!$?\l!#U:\!#B}$H!#U:$9D!#U:VI!#U/O!z>%!z+-bf0!#U'$1O2S9E!#U>&5W!#U56!ya%!#R3-!#7U+!#UB,<O4!y6MQ1bQ!#U7+RO2!#U45SO4eS9F!x/-UQ6f!#:L/!$wk/!s/+f=!#mn&!s@+!#kp'!sI'!#:H+9G!#:HO!$y%'!#:GN9HQ6q!t],6uO2S9IQ6v!s:/!#lL0!t5'2S9JQ1b!sc3!{[$!~|$!sE3{O2S9MO2S9NQ6}Q9JQ9K!s+$MQ6~!s/$J!#:B&J!#l^E!v{3!#lj&!tn+!#lp09O!#lp\!#:<4!#O_&Q8SQ7nO3O3S9P!#:'1!#kR@3!#Ms+!s2/S9Q!#Nq'!#NQ&3!#On73Q53!sb3RO4O!~hb!$T|'K!xR%S!#a4/7{O3S9T!~x4!#MSr9S!#<X'U!#L8:5O6S9V!tT|5?!#nX,9W!#R8I9T!#lr%!#l_&S9X!#lb-HO8S9Y!#kLJ!#=6,LS9Z!#=30b!#j{%S9[!}U+f3O2S9\f4!#k0$!#kM,!$U%$!sE$]!#kW%!sJ%9\Q1bf3!#kK8!#=S<LS9^f!#E]$!$&}&!$'f$9_!s8-!#|P,!#57&Bp+01bp+02:O7!#4YL!s+$!#=OX2[!#kuET!#=O2`!#8F3UO4S9a!#=O-XQ6e!#3]F!#Fj;96!#3;F!~Q'2!s6&8\!#Z:0f1!~j$S9b!~Za!$VN$!#Y|1iO2S9cO3S9dQ9DO3!$_o/!}2xv!~`$c!t1'8jO7S9e!#?mK7C!}E'IQ5D!#n%'S9f!},V!#G=:bQ2DQ9]Q9E!$tM&!#um'4O2S9gf5O2S9hQ1Tf2Q1`Q5Z!#VD%9i!|lF!#GA+22!#UJ3!#@w0!|g+8p+023!|bOQ1T!#@x&TO2S9j!s4'WO2S9kO2S9l!{l4XO4S9m!{l/[Q6d!{lN!$;$S!y\;9W!#8i:3O6S9nO7S9o!yM'g0314S9p!{}VDQ5MQ7B!#FX&6!y[H!yI+!#{]&0O!#FT%q!$I6%1Q1^O3g031XS9r!y':Lf0Q1g!xS+p+028!#tjO!%R-%sQ!xL,!$N{%2S9sO3O1!xP4[O4eS9t!xP-\Q6c!xPJ!#U,B!#T|&8W!s+$XQ7lO3Q7nO3S9uO3S9v!#5h:!#54g9d!#y~,DO3S9w!#5%Q9e!#?W}H!tS'!{?:7O6S9x!ts-!{7XF!s+-D!#OT%yQ5HO3S9z!{S4S9{!#67\i2N4__p!#<F$N!y66!#6H'1`!$JR$S9|!#6Q&9h!|M,4O2S9}f7!$ne'!#6R$5O2!|U$Q!|P1S9~!#6dL!s+$N!|w%!#6m/!#Jy'!#6v5!#6m%!}G%9!}GXkQ!}7%S:0!}:4\O4S:1!#6d-!$Xu'g0325S:2Q2DQ7YQ1`!#`>-H!s0&O2O2S:3Q2N!$L_H!#7:1!#?C%!$?QH!zz%!$3-'!y?;Q4wf!$m1$<S:4!vJGS:5O3S:6!#Q4+6qQ!uK$O2S:7!#yI$:7!#F9%S:8!#g1&!v719!v7+9!v7'!$+~$bf0!z#$!z[$!$[:Gg032\S::!t13?!y;/O2S:;O2S:<!tx&=!u4&:<O2Q4z!uB,!sl2A!#lE-O2O2!#Hc5S:>!|K,!#[Mr!#D/$EQ9DO3S:?!$|b0:@!#BaI!#H+$[Q5IO3S:A!sl0!#[^ZQ2DQ5SQ9EO2S:B!$wQ$:C!s?&1`f1f!w=$DQ5WO2S:E!xF&!#[yAA!#b9-!$z=,:O4S:F!zj%!zgG!s+$I!z\$9!xb&GQ6v!s4%!}7H:=Q!xGa!wd/!xiV9D!$>W/S:H!#x1B!#TtE:A!~q+!sS?!y9%!$?N-:I!#9hP!vW,:C!#i%'!~G$J!#x#%!#pt'DQ8:Q5ZO2S:K!#3G%K!$?#F!yKFp+01e!$?%TO3O!uU%C!#4}%3|O2eQ!$9'+`O2S:L!s4'aO2S:M!#bu5bO4eg033MS:N!#9'$O2S:OO6!s$7g033nS:P!sh/!$l7%DQ6lO3O4S:QeQ:Qg0355S:R!sy$!t@':Q7TO3S:!$nP&6b!s/'!$l~'!$mN'!$n$'!$n['!s\+!$o\'!$p7&!$pj'!$q?&Q6D!#;>&O3O3S:T!$VQ$S:U!$V^+S:VO3S:Wf0O4Q!uJ+:Q7TQ:WO4S:XeQ:Xg036CS:YQ2!&]U%p+02<Q2VO2S:Z!'1V9!sJ&XO2S:[!'3m$:\!sG6!wj$]Q2eO3S:^!sG6gO2S:_Q2hO3S:`!sG6kO2S:aQ2mO3S:b!sG6pO2S:cQ2qO3S:d!sG6tO2S:eQ2uO3S:f!sG6wO2S:gQ2zO3S:h!sG6|O2S:iQ2~O3S:j!sG53!|b$kQ3!w;$lQ4!yy$!s'$nO2S:oO2S:!tv$qO2S:rO2S:sO2S:t!%\d$RQ:YQ:\Q:tp+01N!s4$^Q:sp+01J!s4$`Q:rp+01F!s4$bQ:qp+01B!s4$dQ:pf}!s1$fQ:ofy!s1$hQ:nfu!s1$jQ:mfq!s1$lQ4mfpQ2U!$4&&!s$/!uO,!xf$Q!$_e'<!$_e~!$_eX:O!$_e0!s6-I!s6'!$_eP:O!$_e&!s0$C!s0'!$_e'!%dH$4S:u!$_b$:vQ69O2!|%1:[!vX&:vQ5oQ6:O1S:w!sL4]!sL,6EQ69Q6ZQ2d!#AZ$x!sT4_!sT-F!sD4a!sD-ZQ2lO1S:y!sL4c!sL1=O1S:z!sL4e!sL01WO1S:{!sL4g!sr1yO1S:|!sL4i!uZ1F!sR$}!uZ%}!sT4k!tH1!'Dn':~!sQ&4mO2!s$5S;0eQ;0eg036^S;1Q:v!zp&hg037fS;2!$>|$8FS;3O2S;4g039NS;5Q1sQ;3Q2TQ69O4Q5hQ;4Q!s=+1WQ:w!s=52_Q:x!s=6fQ6F!s=6jQ:y!s=6oQ:z!s=6sQ:{!s=6vQ:|!s=6{Q:}!s=531Q:~O4Q4|Q;4!{c9S;6O3S;7eS;8Q;7Q:YQ1SQ1_Q!&2%&!&#p7!s%~!s%B24!%u5&!s$yS;9O1S;:O2S;;O2S;!'l5$!#AR'\O2S;=Q1bQ2\Q!sM%>O2S;?!sM&!#wx1!sH%@O2S;A!so'!%QA$h!sH0BO2S;C!sH'k!sH$j!sH0DO2S;E!sH'n!sH$m!sH0FO2S;G!sH'!'mx$!#6N'!sI%HO2S;I!uH0!$k]-;!u3%!#U3+!'Pv$~!v7%KO2S;LO2S;M!sh1E!sh-N!sh$E!sh120!sh%OO2S;PO2S;Q!vt1Lp!%Um';RQ!#p?';!sh&2Q;!$oV$;SO2S;TO2S;U!sh1H!sh-VQ!$R&';O1Q!tE%WO2S;X!s[1I!s[-YQ!$8='!s[,ZO2S;[!#=Z$;!xi$]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;f!|]$_Q;;!#fz~!#fz:7DQ9nO7S;g!#Kn+D!#eoHS;h!#er+7Jf!v@$iQ7L!#eS4S;jf0!#Jo$!#3771Q3`!|o1k!$c3&;lp,1Sp+02<!#f-O!#jf~!#jf:n!#z{I!$IH$;k!$&|$!#{',O7S;m!$2FO!sp%!}n$!$I$&S;o!x/Kp!x/+f1!#OV%0Q!wB+O2S;q!$2W$!t0%r!xH7sf0Q1_!wkXO4S;tQ:YQ;?Q;e!s/$=Q;>!x&~!x&<!w2A!$p9$RO2!$O|/!|H$!wtI!$QA%@!xo02[O2S;uO3S;v!#ZuNLS;w!#o|,TQ1R!#o|&!#TL'f1!t,&x!#Z]5LS;yf0Q1]!%Kp$+02=!|j~!|j~!|j-D!|W2!w^I;vQ5?Q!|I+!wEKz!|F1f0!$+6'bQ;x!|<$!w;7{f0Q1U!w;YO4S;|!|1$AQ;dQ:YQ9JQ;@!wR~:Q!#xD+!#8cM}!t=&9q!#8Y9~!#w14;!z=v!#p/+!$+T+u!$Kn2<0!#kq+!$|Tw!$&c$!$z`+7y!$'s[9VQ!$4r/;o!#`kOL!s+$NS<1!#sD0!$&M&1O2f!$49$f!'w,%f1!$xk%!{B'f2!{A-S<!#g>:!#rg%S<3f0Q1d!#rj8p+026!xj%6!xjMO4S<4!{l$CQ;cQ:YQ1iQ;B!$I'J!{iU!#3{@B!#8^0!|;MS<5!wC$T!%gX%!|92S<6f0!#Iu'p,3PV2O!%;vMS<7!v1H<1Q!wk%i!wk2h!wk2:!wkS8!wk$EQ;b!wk$kQ;D!t`I5Q!ur%j!ur+HD!urR9!#3$S!~e-!$8801Q7tO4!#?:}!+0G&S<!$X$$c!#3/h!#E^H8d!#EV3!#3dc;!#3d6!u\%!#3i'!#3@D<f0Q1kQ26!#P5-j!zS,5p+029!zSS=!zS$GQ;a!zS$nQ;F!zSH;hQ!#L/+!&]],!#L4,37O1S<!'we%S<?!#L,&<@!&K/+!$3:S!#L2~!#L2h<?!#L25!yZ0!#>sG<A!#KO6!vd+O2Q!#KB7<Bf0Q1n!w$]O4S<C!y'$IQ;`!y'$qQ;H!y'Qx!#Y8+p+027!#@Z~!s%,!$e}:!$Rp/oO3S<DO3!$|<%Q!$RrF!$Fc2!s6'5Q53O4O4f5!s?5!s631Q1sf5O2S<EO4S<F!$GC&!t56!sd58\O4S<G!t8$!$H',!$SUf2Q!&~H$S<HQ5M!s<'7O2S<I!#=[2!t5X!&&{,<>O2S<J!s4&38O2S<K!|:%<H!t;J!#~q\<K!#Q['x!uKb!sw&J!u&a!$<798O6S<L!#3zI<I!$>b$!#:N<!s$%!$;iRi2O4__x5!s4$O!#:n0M!}592@Q1sf4f1O3Q1T!$;H'!$UU&!{b$Nf7O2Q<NQ1Sf:Q1bQ1`!$kk$S<O!#G{,5!#P>0!s+;!#;p0!$<#-O!#<&0Pf0!#fX%!+Od$!&#V$O1S<QQ2>O!+A:/!sC-RO2Q<Q!+Aq$!s=+Q1w!#54+f^p+01`p+01a!$V;'7O<!#5ELO4S<SQ:YQ;MQ;_!s/$JQ;L!#d#~!#d#;w!#Z]0!#R?K<T!#Yr+80f1!#I33!#:;&U!$PD1p+026!#Y^~!#Y^~!#Y^0!%,^'!#Y^J!#c4/KO2!#YfP<V!#Yf321!|M'1!sw$!wG7Wf0Q1}!wG^O4S<X!zd$QQ;^!s/$NQ;P!#b~~!#b~W!#JZ$!#bv9!{?MY!{?,!#I',!#b8&!{K9Zf0!#Ht/p+025!{K~!{K~!{K3!#e{%5!zl,!{SWO!se+S<[!wPK\!{V55!{V-O!{V9]f0Q23!wR^O4S<!{M%UQ;]!s/$RQ;T!#G5P!#w>&B!$hW%!s5,p+01c!y2~!y2k7G!xXXS!#5,S_!xU/!%p^$!xN$S!xN9`!#Q9%^!vq,!v}`O4S<a!xT$XQ;\!s/$VQ;W!#_3J1sQ7q!#Y-;!#Jk@2Q7s!$8R%!wmB!%An,!#4xI:S<!&#,%Q1SQ7LQ1T!%{L%!#4s7:S<cf0!%-l%!&BA/p+01h!voOS<!$eVN1!#hk17!#hk3e!#Ne79R!$zS/1Q9QO4S<f!vhD!$^oC!%Gm[9VQ8l!|C-<[O8O8S<g!#HZS!$lP1!%Cb%2O2S<h!$Ja$9\Q1Sf5Q1Tf3!%CD$<i!|H%3!$&o$<j!#G`-S<k!#Gi?!%C&/!&G~/!xw1!%4V+6!$lINO!#h|$[Q4m!s/$YQ;Zp+01`!y?T1!%%3697O3S<l!yP4m!yP+!%<,D!%;JD!%:7,!yP;m!xj0S<nO8S<o!#NIT!xs7sQ9?Q!${h%T!&Qz$O2S<pQ1Sf6Q!xl$!xb'S<q!s/'r!#MPE!%:R/!~Z$G!xu6I!xu3h!xu%8!xuP!$G%8!$G,&!#PH&g039nS<s!$G/%=!$G/~!$G/X;O!$G/0!s6-!$5/'!$G/P;!$G/';!$G/';!$G/-;O1O1O4!$G+$<tQ68O2S<u!#|^$<uQ;!&{i$!$6u-<sQ<tQ6:O2S<v!sO&v!sO>;O2S<w!sO&w!sO><O2S<x!sO&x!sO>=O2S<y!sO&y!sO>>O2S<!&4@%<z!sO>?O2S<{!sO&{!sO>@O2S<|!sO&|!#N/$!sO8AO2S<}!sO&}!#F'$!sO8BO2S<~!sO&~!#@z$!sO8LO2S=0!sO%=0!sx>OO2S=1!sO&1!sO'!$HB8O2O2S=2eQ=2eg03;2S=3Q<tQ5hQ;2!%d=$O2S=4Q;5!%dK%68Q;:O4S=5Q5hQ!s@0:!s@&6!s@4;!s@&7!s@4<!s@&8!s@4=!s@&9!s@4>!s@&:!s@4?!s@&;!s@4@Q;KO4S=<!s@4AQ;OO4S==!s@4BQ;SO4S=>!s@4L!sZ&?!s@4O!s@&@Q4|Q=4O1S=A!}c;S=BO2S=CeQ=CQ:Y!~w$!x:'!}y+=!}y+=!}y+=!}y/=O1O1S=DQ3ef0O6S=!%DB$Q=EQ1IQ1zO1S=FO!$a3$123S=!$E:$!t:O=D!&&E&!t0%H!t0&H!#MS%!t$'I!t$Xf!s{%J!s{&J!s{2K!s{Xg!s{%L!s{&LQ!uz1M!$DC$=NO2S=OO!$Pg%<;S=P!t',f0O!&Ab%!tN/g03=SS=Q!sN1S=R!t9&R!t90eQ=GeQ:YQ=IQ=!&Ez$3>eS=S!u0,!t5<@=S=T!sN1S=!&h}%=U!vE0eQ=I!t5%KQ=NQ1sQ=S!v0,!t09Q=T!sI1S=!%y,$Q=V!t'3K!t'%MQ4m!t'$PQ=D!s|;Q!sB&S=W!su&W!v13Me!#=K,!xN2g03AOS=X!#=>%?!#=>~!#=>X=!#=>1=!#=>1=!#=>DS=Y!#=A1!{3=O4S=Z!#=8$=[!~D%3S=\!vz&\!vz0!|:3=XQ=[!}s-3S=]!s_&]!xR0!s_:f!sZ%^!sZ&^!sZGg!sZ%_!sZ&_!to1!#9~+S=`eQ=`eg03BTS=a!x_&>!x_~!x_Z<!x_2<!x_2<!#BwS<!x\+<!x\+<!#7|-<!#7|$bO4S=c!xk&dQ!#9d13eQ=!$]A%!s=0!x]%Q25!sB6f!s=9g!sp%!#:K+S=eO2S=feS=gQ=fQ:Yg03C]S=h!$n;%>Q=[Q;5g03DeS=iQ3Eg03EkS=j!&_a%!$PY/1Q!']G/=kO3S=lQ3HO4S=mO4S=n!#O/%!yb%3tO2S=o!s4$!$QP$=k!$~l%S=p!#]U~Q!$Sw,!#wdE!#vA';u!&1&PLS=q!tr&;!,N6$^!$=p$2[O!$wQ-!#]=+=rf0Q!$S|+>!#a#~!#a#O!$RxK!$-a0=!$Sm+F!vXRs!vX'q!y8%f1!y6,!vX7tf!$Ri-!vXP!#:?%!wf&Q7QQ=[!&N$$=u!$O0$=vO!%PT%Q=u!tV,O2eg03G1S=wQ=[Q=lO2eQ3Ep-0g03H6S=xQ!|E$Q=mO3S=yg03HSS=z!|n-g03IWS={!sO0|O4Q!sy&|O2!'@F0eQ=n!#<J$g03J4S=}!}d/!#IL$!sr$O2S=~Q=mQ4|Q=~O1S>0O3S>1O4S>2eS>3Q>2g03K=S>4p,2fxQ1Hg03LIS>5Q6AQ5hQ3EQ3H!s/N5PQ4|Q3EO1O3S>6!#3m%>7!s,%8Q5hQ1>Q;3O1g03MTS>9Q6CO1S>:!sA-Q>9Q6GO1S>;!s<3M!#7<%!s9-P!s95T!#7R%!s9%O1S><!#7L+S>=Q;6Q=BQ>1p+02@!sd$!#9|~!#9|M>O!#9|0!s6-I!s6'!#?]B>>Q5i!#9}+>!#9}'>!#9}'>!#9}-!$;}$4S>?Q5kQ3!'Ce&?Q3=g03NYS>@!$rB&!$lc:!,5i10O1!s$=S>AO1S>BQ5hQ;3Q5o!#:g$!s4%!t63!,?c0!,7o7>!yV$D!sg&:w!s~-gO1S>E!s7-hO1S>F!s7-iO1S>G!s7-jO1S>H!s7-kO1S>I!tm'_!s/'R!s/'W!u0-^!u>,_!si,5t!s=+5oQ5u!s40v!s40w!s40x!s4+:x!s~'!u3':y!s/'z!s/'{!s/'|!s/'}!s/'~!s|,62!t2/63!s404!s405!s406!s407!zG%!|n$3!s$AS>J!s,%KO3S>L!sO?MQ4|g03ObS>NO1Q3dQ6OO1S>OQ!#@Z$!#W7'!#V~'!#Vm'!#V\'!#VK'!#V:'!#V%'!#Up'!#U_'!#UN'!#U='=@Q!#B`4;S!#B`<!sB8f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=85p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=860!s=9!y>962!s=93!s=94!s=95!s=96!s=97!s=%!#]I<!s$KS>P!sA=Q!tF$iQ=lQ4|Q=i!#>O$RQ4|!#@,%=iO2O1S>S!sF'Q5hQ;2!s%'3!#bt$>TQ7:O2S>UQ;3O2S>VQ;5Q!s4$!s/$TQ7:Q;5!sV%!#KZ$O4!%iZ$6T!us%!sYD3rO4!&$^$6P!sYKp!sY+M!sYKm!tg+G!sYKb!sY+C!%+Q$>V!#6m$S>W!s,%XO3S>YO9S>ZQ:WQ5OQ;2g03PhS>[Q4~!%>p$2S>\!t0$!s9+Q!sU$O4S>]!%VH$>\g03R1S>^Q1HQ!#D,%PQ>8Q>=g03S2S>_Q3;!#Ao$g03T>S>`Q1sQ>>O2Q>1O5S>aQ!%@1&8Q>]O3dQ5Qg03T^S>bQ16!'DQ$6f1O1Q!%2f%6f2O1f1f0!&nq+3U<S>c!%F6$Q!s/$1O2O3S>d!#Ii$!sN%Q>c!&%T$!s/%!&73$!sx%3O1!sA$!'>h%S>eQ>d!sB&4O1!t$$!sB&g03Uff2!tO%f0n20!#H6&12!s-%0i2P2b!#^@$Pi2Q2b!&`Y$Q!s+$HS>fQ!uR4>epB112P!s+$Q!s+$HS>gf0Q1;Q3<Q2WQ3;O1S>h!%}B%3;!%Zl'>c!sK%!uO$Q1;Q>hO2O3d!&'B%CS>if4f3!u&&L!'@a+1Sg03VJS>j!#YX%A!#YX~!#YXX?!s6,H!s62!%V<'!#YXP?!#FY'?!#FY'?!#FY-?O1!#uQ+>kg03WOS>lQ>ZO1S>m!z7$1SQ3DQ2@Q3EQ!,R|$3XSS>ng03Y[Q;6g03ZcO2S>oQ>mO2O2Q3HO3S>p!%:i%2R!&0w%>q!%DP%C!s5%rO3S>s!#Q`,0!wm%[fS>t!#Nq%@Q>kQ>ZO4!'Hc4A!#HV%@!'e=$>u!sC'f0!%<&%!uG$\jS>v!uG&wO2O1g03]lS>xQ>k!se$g03_3S>y!sJ&zO3!sw$!+lI&!{0$2!'f{-1SQ!y]+B!y]~!y]Z@!y]2@!y]2@!y]T@!y]+@!y]+@!y]/@!y]0{Q!yP0!xw+!xn+D!xn%|O3S>}!xn2Q!xi+AQ>{!xi:B!xi&A!xi&~!xi5{Q!x\%Q>xQ>{!sv&!xJ9!'OkI!+|D%2!+|D$S?0!'On$?!&nR$!'M7_B!'M7/BO!'lE,BO!$+Q,O2S?2!'g'%?2O2S?3!'P6,?2Q?!uO%!'P7?F!wD$?4O3S?5!wD/O2S?6!v5+!+Gj0!{]2D!{]~!{]ZB!{]2B!{]2B!#UpE?7!{`2B!{`+B!{`+BO1Q<RO4S?8!{W%?9!{W=!w,%:!{K<CQ?9!{K/?0!{14?9!{1-?9!s\%!{14!we0E!we~!weZC!we2C!we2C!#4DSC!wb+C!wb+C!#4D-C!#4D-?;Q>m!$^N$!wk1!{~+G!{~%<O3S?=!ww<DQ?;!#4D9E!#3#%D!#3#%>!x9+1!x9';!x9/;!sS%!x92!#4<I!,'7%2!,'7$S??!#4<%@!#4<dF!#4</F!#4<-F!#4<'F!#4<$A!#4<&AO2S?B!#4<-AQ?B!#4<D!%B7$?CO!']P2?D!#499!{L+G!{L~!{LZE!{L2E!{L2E!{LTE!{L+E!{L+E!{L/E!{L%S?E!{O&FQ>mf3!{O52Rf6!w3%GQ?CO3S?H!{L<G!w%&H!w%~!w%ZF!w%2F!w%2F!w%TF!w%+F!w%+F!w%/FO1O1S?IO4S?J!w+&K!#7\/?!~I+4!~I'K!~I/K!vs%!~I3!wh57!wh%L!|+&K!s5%MO3S?N!wt<H!wt&I!wt~!wtZG!wt2G!wt2G!wtTG!wt+G!wt+G!wt/G!#8E/O!#7S9I!#6>%H!#6>%P!x0+5!x0'O!x0/O!sS%!x00!#7QI!,69%2!,69$S?Q!#7Q%R!#7QdJ!#7Q/J!#7Q-J!#7Q'J!#7Q$S!#7Q&SO2S?T!#7Q-SQ?T!#7QDN!zK%U!#7Q4V!#7Q9!{C29!sg%W!sv&M!s5%XO3S?Y!{C<K!{C&L!{C~!{CZJ!{C2J!{C2J!{CTJ!{C+J!{C+J!{C/J!{C0Z!#43/Q!{%+8!{%'Z!{%/Z!vm%!{%1!w1/L!w1&M!w1~!w1ZK!w12K!w12K!w1TK!w1+K!w1+K!w1/K!w10[!#3N9M!~;&L!~;&\!wK+9!wK'[!wK/[!sS%!wK-!#3LI!,=~%2!,=~$S?]!#3L%^!#3LdN!#3L/N!#3L-N!#3L'N!#3L$_!#3L&_O2S?`!#3L-_Q?`!#3LD!,>{7S?a!#Ct:!z['N!z[&O!z[~!z[ZM!z[2M!z[2M!z[TM!z[+M!z[+M!z[/M!z[0b!~f0]!zA+<!zA&!vX%P!vX~!vXZN!vX2N!vX2N!vXTN!vX+N!vX+N!vX/N!vX0c!}R/c!yv%!}R0!}=3Q!}=&P!}=&d!w3+=Q2WQ>AO1S?e!sH,O3S?f!&g{'!wh&!s[2!wh+Q!wh~!whZO!wh2O!wh2O!whTO!wh+O!wh+O!wh/O!wh0gQ>B!wh+g!vw%4|Q>NO1!wm>R!wm&Q!wm&h!w8+>Q!we%!s@%!#47&ef0O1S?iQ?fQ>fQ!#nM&!-@2$>A!-?M$?jQ?e!#nS%>A!#nS1?j!#nS'?e!#nS0?k!#A:&!su,g03`6S?l!s7%O2dO3S?mQ?eO3S?nQ3uQ1<Q?eQ1<!uS5!,K`%2!,K`$S?o!uS+@f0!s?,O!&rA$Df1Q?jf0O6S?p!ss5S!ss&R!ss&q!ss+?Q?j!s@,O3S?rg03`YS?s!#CW%@!-F=,3O1Q2UQ?l!s7-!uM$Q3DeS?tO2S?u!{T0T!{T~!{TZR!{T2R!{T2R!{TTR!{T+R!{T+R!{T/R!{T0vg03a7S?wQ>MQ?tO2!{a$2WQ>CO1S?xf<Q?tO1S?y!zF$<Q?xO2S?z!,Nd%<Q?uQ?xO3S?{Q!wm+A!-L&,iO1S?|!wp,?|!wk-}O2S?~!wk0U!wk~!wkZS!wk2S!wk2S!wkTS!wk+S!wk+S!wk/S!wk/@0Q!wf&}!wf,1`!&Mw+!sk$!ti'O!'[R+O2O1S@1f=Q?}O1S@2!x2&@1O2S@3!x2,~Q@1O3S@4!x2,B!x2-aO1S@5!x2,@5!x2,@6O2S@7!x20V!x2~!x2ZT!x22T!x22T!x2TT!x2+T!x2+T!x2/T!x208!x2&@6!x2-^O1f>Q@6O1S@9!wc&!s>&O2S@:!wh+!w#%!s>$3S@;!wm,C!wm-YO1S@<!wm-<!wm-=O2S@>!wm0W!wm~!wmZU!wm2U!wm2U!wmTU!wm+U!wm+U!wm/U!wm0?!wm'=!wm,!&Wu1U!||+U!|q$!|s$@f?Q@=O1S@A!|s'@O2!x-,>Q@@O3!w~,D!w~&2T!wv,2T!wv-BO2S@C!wv0X!wv~!wvZV!wv2V!wv2V!wvTV!wv+V!wv+V!wv/V!wv0D!wv'B!wv<V!wv+V!wv,Ef@Q@BO1S@F!wv'E!wv/CQ@E!wv/E!|v-^O1S@G!|v-G!w~-HO2S@I!w~0Y!w~~!w~ZW!w~2W!w~2W!w~TW!w~+W!w~+W!w~/W!w~0J!w~'H!#:q/!tL,!tf+!wv%KfAQ@HO1S@L!wv'KO2S@M!wy,IQ@KO3S@Ng03b;S@OfF!wD$p!|I$!+hX1XO!#Vf&X!#6j$PO2S@Q!tB$!yA$p+02U!#G=%!#VG$!-]i%1<!t?%f0Q2]!#Fq&S@Rp+01lQ2RfF!sN$f>Q2XQ5O!$44$!s2$hQ3D!#F?3O3S@S!sB'V!sK0!yz$O3S@T!s=0?|!s=&U!sT15!s=&!sk2<!s=&WQ4|Q3DO1S@XO3O3S@Y!x9'S@Z!wL$2O6S@[!uk3`!uk2e!uk,\p+01h!uk&`!uk%`!uk-`Q!t$/]!t$'!}Y4X!x_+!wT&^O2S@_O1S@`!tJ0W!x63Y!x6+!%bh$@aO2O1!tp,bg03cQS@c!{r$!tJ%WQ@_Q@Q!';`&<!$?o&WO2S@d!%C6M!&cXA!$e+>:AQ5MQ:?O!%Pr%!%7~K!tI,!#Os$2DQ7\Q5TO2Q:BO!+^-9!vI$_!vI+_O!+^-YO8S@e!x]&VO2f1O6!xB,@^O1!ws2@a!wR,Q!wJ3^Q@PQ!w6P!w33!'wi-!w3?9yQ5MQ9w!w3NS@f!w,01`f0f!yw$gQ9|!w-1S@h!w'9O!%|VMO8!vv%@TO2f0O6S@if5!v{,1`Q@!'E</@j!w44!/?4,Q!{n1!wB4j!sS1PO2Q!{`~!{`0!&|y$!'Mk'9w!$q8'!{k]1`Q@g!&0=$`f2Q9|!#fp%!{q5!uj+!wu73!wuVUO2f4O6S@kf3!wu&@`Q@bQ!|7'@WO2f2!+H0I!v|H!%n39L!%E+B!$rE@IQ!&p8/@l!%P7+!%pE[!+l6'S@m!tMBJ!sV$!&w<'@n!+t@$!y&W1bQ5U!&vJ$@oQ1TQ5W!'D@$@pQ!$rt'5[O2S@q!sE$[!sS$!$t3,!%Fg7f0!#6=,!yU,!#6G'fXp+02C!&p8N!}$~!}$-!|z%9y!'@X3HO3S@rQ9yO3S@s!$w|$@r!}D^!$vN$@gQ2DQ5YQ@gO2S@tO2Q5Y!%+z%!}F4!#F,'!vz6!}GPA!#u-EfHQ?mQ1<eS@up+02[Q3=O!-~b43?!#IS&;Q3?!#dZ$@vQ1<ef!-~5%@wO3S@x!#uadZ!#ua/Z!#ua-Z!v3+Z!#8@$y!#A3%@yO2S@z!#ua,@yQ@z!#ua+!#f{%R!uG&!/3U%!#dY&W!uG$O!/#D%@{!#v54f!-@95S@!|^$}!#v56!w@GI!#f[%\!w9&AO3S@~!v_e[!v_0[!v_/[!v_+[!v_$A0!v_&A0O2SA!+ta-A0QA1O!#yB?fK!#y?7A2!v05!#|PI!,}U%2!,}U,SA3!v1e\!v10\!v1/\!v1+\!v1%4!v1'4O2SA5!v1/4QA5O!#|MC!,~O7SA!$NV=!y:=K!y:&^!v//7!v/e]!v/0]!v//]!v/+]!v/%8!v/'8O2SA9!v//8QA9!y:B!$3%$A:!v/5;!v//!uz>L!uz&_!#4I02Q!/3:+A<O3SA=!v6e^!v60^!v6/^!v6+!#bj$A>!v6'>O2SA?!v6/>QA?!#4'52!/42,A@!vK02Rf4!vH%AQ2Rf!-G_7SAB!vQ,!|`J!-#@%2!-#@,SAC!vGe`!vG0`!vG/`!vG+`!vG%D!vG'DO2SAE!vG/DQAE!vG%SAF!|c?!-$=7SAG!|c;!y^6N!y^&a!y^14!y^/HO3SAIQ1SQ!t]%!wc,!x%/J!tr0?GQ2RfP!x+%K!tr5LO!$DW&!t]0O!t]&b!t]15Q3@f1!t]&MO3SAN!wtZ1!wt,a!wt0a!wt/a!wt+a!wt%O!wt'OO2SAP!wt/OQAP!{=65!v:/Q!v:1LQ2RfQ!x'9R!$B^K!-$,%2!-$,,SAS!{+ed!v60d!v6/d!v6+!$sf$AT!v6'TO2SAU!v6/TQAUO2O2SAV!#8i@!-%&7SAW!{+:!yG1Q!yG&d!yG17Q3@f!$&e$SAXO3SAY!v7Z4Q!u6'!xI+8!xI/Z!#4`2:!{Z%[Q2RfT!s2%\!uT5]!{d%!t_V5!wp,e!wp0e!wp/e!wp+!+]W$A^!wp'^O2SA_!wp/^QA_!{$69!u]/`!u]3;!uQ%aQ2RfU!x09b!{/Jj!{/&!/&},SAc!{/eh!v=0h!v=/h!v=+h!v=%d!v='dO2SAe!v=/dQAe!#@oD!/'}7SAf!#72:!uPU7!uP,g!uP0g!uP/g!uP+g!uP%g!uP'gO2SAh!uP/gQAh!xg6<!xg/i!xg3>!xg%jQ2RfX!s2%k!un5l!sx0=!sx/m!sx3?!sl%nQ2RfY!ve5SAo!y_Jn!y_&!/+P,SAp!y_el!w50l!w5/l!w5+l!w5%q!w5'qO2SAr!w5/qQAr!y_D30!y_9s!y_:!vd,!w&/t!w&3B!w&%uQ3!#<{1SAvg03cnSAw!w%F31!w%%30!w%/!#R?eo!w%0!,lR-2!,lR'2!,lR$A!#R?&AyO2SA!#R?-AyQAz!w%E3!w%9{!w%5fAQAw!v,>!,}~%2o!#9u0B!#Au-|O3SA}!vAe!,{F/2!,~%-2!,~%'2!,z{$A~!vA'~O2SB0!vA/~QB0!~S6B!yU-B1!yU3!$zy$B2!v_&!,zP7SB3!v_,f=Q:Y!}X5o!vN&n!v:%B4!vQ+AQ3@f=!s=&5O3SB6!vQZ=!vQ,m!vQ0m!vQ/m!vQ+m!vQ$B7!vQ&B7O2SB8!vQ-B7QB8!#H_%B9!vT0A!vT/:!vT3!%+?$B;!vT&1!#525B<O2SB=O2g03dHSB>Q1HQ!v5-[!#@n%!vO%QB5fKf9O6SB?Q:YQB9QB=f5!s1$:QB<f!x#'!#wB&f]f1O!#w>0!x/&2!tY%012DfUf1g03eOSB@f1Q@ZQ3GQ5Qf0!uw$B;!%3=%2SBAO6i2R2Hr!s_$!/ZN$0O4SBB!%kw&i2S4Hfr!xt%Si2T2B!s2%!&7t%!%6''1012!s/$0!$Jc$Ci2U4HRI!sT%U!sT'11!sT;V4Hms!sT%V!sTEW2m!sR%W!tV+!sR-123!sR-X2R!sR%X!sR=i2Y1epB212Yi2Z2A!'i:$Zi2[2A!&,x$[i2\3A1!#r:$\i2]3A1!+8k$]i2^3A1!'fL$^i2_2A!s?%_i2`3Hms!s3$`!s+$Ci2a4__rc!s4$!,gj$`i2b4Hinv!s4$b!usEc3Hf!wy%c!sSEd2H!xG%d!sRC!s+$2!vn?!v=%e4Hsok!s4$ei2f3Hfb!s3$fi2g3Hv!s3%gi2h5Hpin!ut%hi2i4Hsc!sk%ii2j3Hs!u{%j!#>LI<!#3r%;!#3[%C!#:L$BD!#71d:!#3^/:O1Q4eQ4f!#3:,!s6$!#DdD>!~q%SBE!#6J2F!#>-6eQ3{Q4^O1g03fZSBGQ4^!#s7~!#s7H!#rbD!#r5E5?Q!+\l,!#r2Z@oQ!#qt$@qQ1bQ5[!+[X%!v|+!w&'!#qi8!'nG/!#qi,8!&Ht$!#qiMO2O6!,_Z&_Q3|Q4^!,_Z1BHf0!'cA&i2k2I!%DQ$k!,dA&3|Q4WO2Q4ZQ4\Q!,v['4`Q!,vE'3|Q!,u]%4!+L0H!xl3!'tWO5>Q!,l7-!we;!tj,3|O3!'tb&!vRG!#3\$!uv$!,g-n!zs:n!#{N`>!#zW/!%oJI>!,hD/!#zW[T!#zW&!y>&5XO2SBI!w@,5[!#?M,!{Y8Q5\!w_W!,hI;!sO$!,hC03|Q!,g~,3|Q!,e-'3|!s+$!,e-t!,db'3|O2SBJO2!,deA!'~`,!,]D&!'jZ+!'jl'!'j~'!'k8'SQ!'k\2!'kn'!'l$'\!s/'!,ZY$VQ6`Q6aO4SBKQ!,Yj+BLO3SBMO3SBNO3SBOO3SBPO3SBQO3SBRO3SBSO3SBTO3SBUQ!,AU1BT!,AU7!,A<07ZQ7]Q!,>017aQ7cQ!,<IW!&I_+!&LJ%p!s/'k!}@'O3!&zM3!&Vd,2O!'0lDz!&R4\!%y_FH!,8?+!'Dm6!~qW!$-J$!&xt3!,7]$!'0dUBV!w2081!'=<$!,7/$T!+Jo%!|=$TQ1^Q!+Jx$bQ9]!+JlL!&t,&BWf!'8^'!$J5&!#;E'p!'11'!':2%!&SPM!s+$!+JW285eQ!,682BSQ!,1%1BR!,1%Z8?Q8@Q!,/&88GQ8LQ!,%z=!+jOI!+~r,!+ibb!#9A$@!s|$dQ8b!+G[+BX!y\+!+w%P!s+$!+g{<!-$H$5VQ8rO2O2Q!+unu!'}g$fp!+gNl8zeQ!+tU2BQ!+tUZ8|Q8}Q!+rt892Q94Q!+pcd!+ovm!y:19:!y:-Y!y:+!+n7o!y:+9!+|B$BZQ!+mhu!y=u9BeQ!+lO2BPQ!+gX1BO!+gXW9GQ9HQ!+ez79LQ9NQ!+coa!s%%!'8449PO3SB[!+cjM!#<a/2Q8\!'6X0!s201!'7D9<F!s1+53!'7>0SB\O!'7Ec!{;-9T!#=/%8gQ8aO3SB]!$I#+!#=+^!+dq$B]!srJ!#?;:UQ9xO7SB^!|{,Y!'3}X!s+$O!},:sQBI!'2|$5Z!#=r,f6O2f7!s7&b!+bH%!&:<%!,ly$Wf4O2SB_O!'fC'B`Q!,/?-!#>P,SBa!#>YE!'3r5f0Q!+b>/!#8Y,H!~B5!|T+:f>!'3?':O:!~>c`eQ!+a>2BN!&k_V!&u^3!-D'$!{q03Q8]!{V%!+R^`!zE%!+w|'SBc!zH]8jO7SBd!zH,!+_Aof3!+_=$!yS$f5O2SBeQ!+^uQ!'#5'?O!+hf%Bf!s8/!#YY'!#Ym+!yD+<p+01`!+_/O9leQ!+^S2BMQ!+Y;1B!'9hJ!&qw;<D!&qi2Bg!yY+!y7iw!#4VI!xm/!+Uw]!s+$!+Uo8f3Q9|O2QBeQ!+T}Z!xc0!$Xa1!+T}0!xc%p!+T}S:0eQ!+TW/!#Sb+Q:6Q!+QJ'!+Q%%TQ3|!&\I'!-,=H!+J9c!#;IE!$ev+!#\5J!+IU-!#\3[3|Q:B!#\3':EO2!#[t;!+NMU!+NBW!#ACG!'RQ+oO3!'RCH!'-P28\!#@]0!+~4;<F!sO1!#A%D!#8$D!#?',!sH:!+Of,!#8lP!yN@!+[p$!+r9+!$ZlFc!#Xu?!+P8$!#A<u1bf4!#9}'<Nf6!#@}'4f3!$[/%!#AC+!sD,6Q!+|N1!#Xi$2D!sa%4O2SBhQ1`f5f6O2SBiO2SBj!#Y-$Bj!#Y->!#AYY!#5L1!+Qt:!#AW'1e!#A\Y!+Q~-!~-%7O2eQ1TQ:MQ:L!+Qh4BKO4eQ!+QX:Q!+QS9BUO3O4SBkeQBkQ!+QN$!+Q>'BKQ:VO3SBl!+Or5BlO4SBmeQBmQ!+>O';<Q;fQ!++=-!'{5-!'rS-!'mr-!'fQ-!'`X-!'Pt-!'I9-!'@m-!';B7!'7hU!'7M,!'7'D!#Zf,!'5tf!#TI'<h!{N$!'5Cef;!'5@~!'5@I!'4oO!#XF,!'3ylBZQ!'3Iu!v{%!'3Fr!'&9%Q!&}{%!&ji$>3Q>2Q!&_>+Q!&_9[3HQ!&_9'!%'F%B!,;r$BoQ!&]b3!&[C$!&Zi5Q>@Q!&Yk9!&Y34!&Y''!&X{'!&Xs'!&Xk'!&Xc+a!s/'!&XcBaQ!&UU?BpQ!%S@%Q>OQ>QQ>RQ!&J>,>YO9SBqQBlQ5OQ!&FQ3!s@$O4SBr!&FQ&Q!&FL1!vN%!&E~/Br!&E~$Q!&B7<Q>jQ>kQ>lQBqO1SBs!&>t7Q>nQ>oQBsO!&>`'BtQ!&>=3Q!&>80Bq!%^U'!&=v7Q>v!tD&u!%Vb&!&=l%Q>y!s@&vO!&=gH>{Q!u20BtQ!&:<B!tm/!&9z7!te-!&9z%!t]:!#y[8!&9Rx?2Q3|!$1y,!s6$!t[$;Q!&8OD?9!vE4!&56B!vE-!&568!vE,!&56&!vE4!tL';QBs!&1},BtQ!&1cB!tL/!&1I7!tL-!&1I%!tL2!wc:!&0yw?A!wc2A!#~b%w!wf%!&/|=?FQBs!&+h,BtQ!&+Q??K!v:0!&%:7!v:-!&%:%!v:3!t:,!&$o>?O!t:0!%}D7!t:-!%}D%!t:0!wL:!%|tw?S!wL2S!wL&x!wL%!%{w=BtQ!%{T??Z!v$0!%xC7!v$-!%xC%!v$1!%xC0?[!sx0!%tp7!sx-!%tp%!sx-!vx:!%tHw?_!vx2_!vx&y!vx%!%sNE?b!uf0!%p=4?c!uf/!%m+%!uf/!%gN$?kQ?nQ?pQ?r!%K_%!%cg'?vQ?wQBp!%`Q+?xQ?yQ?zO6Q!%`%'!%_Q'!%\@$Bp!%\@+@1Q@2Q@3O6Q!%[L'!%Zt'!%Wc$Bp!%Wc3Q@9Q@:O6Q!%W9'!%Va'!%SP$Bp!%SP/3|O1SBzQ!%S''BzO2SB{!%S--Bz!%N6'!%R^'!%OM$Bp!%OM+BzQ@FQ!s`/C!s`0!%N@&!%K/$Bp!%K/+@KQ@LQ@MO6Q@NQ!%JD13|p!%Ix1@[Q@]f1Q@if5Q@kf3f2!$=hg!%6S]!%5{'B|!#rfG!,,{'!$>Y<!#U#'!{B%}!#L{%!#<U$!$>iN!$Fs~!#a'I@s!#a'P!%5t'>O3SB~!%5[/!#a9^@t!#Y4&Q5T!vw%C0Q9]!#aD<!%5fBfX!,f2N!%5h:!%4ex@y!#5~0!s6$!#C'%!%3<N!%2rxA0!tl1!s6$O2SC1!to$!%1{L!%1VxA4!tm24!tm&!v^%!%0\J!%0:xA8!tk2!/X3%C3!tk%!%/@<!%-bxA>!t^2>!t^&4!t^%!%,MC!%,$xAD!te2!/Me$SC5O2O;SC6Q!%+-A!%'P$C6Q!%&b+!%&+xAO!tx2O!tx&7!v_%!%$x;!%$SxAT!t]2!#6'&8O2SC9O;Q!%#Y;!$~{]!t#%!$~+yA^!uI2^!#5c+!$|l:!$|GxAd!tX2d!v{&:!t[%!${M~!${M-Ag!tV2g!tV&;!tV%l!uy$mQ!$yI:!$x|xAq!td2q!wn-!$x#:AtQAvQ!$w<7!$voxA!#<I1!s6$O2SC<!tw%!$uuD!$u<xA~!tf2~!v\,!$sy4!$s=xB7!tR1!s6$!tR%SC=QB=O2Q!$qI$!s4$f5Q!$oy+!tl$S!s+$!$okC!s+$U!$k?GV!sLH!$oUC!s+$X!$l3B!s+$Z!s+$[!s+$!$\+$]!s+$^!s+$_!s+$!$nt%!s+$!$nl%!s+$b!t|Hc!sLH!$nWi!s+$!$qz$!/OO$g!s+$!/L9$i!s+$!$n%9!$mY{!yz0!s6$O2SC>!{Q%!$m$<3|O1QBGQ3|!#PB~!#OmE!$l30!#Om>B}Q!/R`%>O!#ObQO2O6Q!$j\-!v&$k!$b}Ki2l2C!$k3$l!/PN'K!#~2%2O1O!/s3+23!$~q$4L!wQ&?O!/r}/!sF$!s;$1TQC?!s;,O!/r}+!sJ+O!/r},4!s~&N!#3M%Q!/ro15O1Q4F!s~%!/nW0!zP9!/i{^!/rM2!/j'4!tM%9!/pW=!/j:$C@!$'0$Q4Q!uN$!sC1AO2QC@QCA!$oo1CBO!/p_'CCQ1`Q2LQCCO1QC!#H2$+029!/xz3!/iy?!tE$6!w&&V!x&&DO!/om'`Q4X!tp/!/i_$CE!uJ0!s;&F!xa+CEQC!wZ&CFQCE!xS%!s<&O!/ou'`Q4]!t'/!-H>$!t$/!,gH%!xc,CAQC@!t$&@Q!vH$!xU8!${&3?!#wP%>!${&$CG!${&$CH!#4Od=!xu0=!xu+=!xu>=!vQ%I!u~&!%0;'=!#Vg'!sH$!v</!sY&JO2QCIQCJ!y33K!y3-L!y3'LO1QCK!#>B%!$|M=Af!t'$M!%3q3CN!yT>DQC>!tl&!/ln$CO!u\0!s;&P!yf,!s@'!,>/$CQQ2DQBJ!s;1RO2SCS!x_'QQCR!x_&RQCQ!ya&!s<%SCTO3SCU!v|3<!so%V!v|3<!v|+<!v|3!sY&WO2SCX!z--IQCJO2SCY!tP$JQCIO2SCZ!$qp%!t-2!$C1/!t-1!,k6$C[Q!/py&!t~/!sC&\QC[!xD3]!/q3&!sV/>!sV%^!tN3>!tN+>!tN3!sY&_O2SC`!#aKP!#aN6!$>p,8\!/&;-!-1Z&Ca!#ap`!%p$0<IO3SCb!%p0$CcQ5?!sH&B~!s:&d!$XQfCdQ5?QCc!#c6OCdQ5M!s[,!$=zV!w20!,y`&f2O2SCe!xR&@!#N^&f!s>%gO2!}9'0f3!#65$B_f!#vQ$!z[/5!/z`$SChf4O2SCi!s>$eQ1Wf5O2f4!%;o/!#d47!$2+$f!-yX4!''S/!zA&F!/il%6!#@5L!#Ea$!#?G&C_QC^O2SCj!#i1l!x,F!yV+!#h,U!w5%CgQCg!vj$!#gl4!vN@O3!vJW!%#GNCR!#9|%CT!#69$!#3l2k!%#d'CWQ1!/hd?>u!#<$%l!#<$d?!#<$/?O!-R,,!/hT0SCm!#:p&m!0Gw$!#:o<>r!#:c4n!#:c6!s-$4SCo!$RY%!uq>!uc~2?O1!/hZ+Cp!u^'pO1SCqQC[!ub&!u:?!$U+&!$F5&=Q=dO3SCr!%'3Q!/]r$!/_{$RO4SCsQ!%&x/!/`='R!,r>$CtO4SCuQ!%'i2!%'N']Q2M!sW$C!-<i$CvO2SCw!/`&$Cx!sV1Yg03gng03i6SCy!$:9'6TO2QCyQCwQ:~O2SCzO2SC{!/`',C|!u71!tG/^!t{$CO2!u$&}O2SC~!sG'!/`B$CO2SD0O2SD1O4SD2!%,K,D3O3SD4O3SD5O3SD6O3SD7O3SD8O3SD9O3SD:O3SD;O3SD<!$p9+=!/`2/<!x\+<O1fF!$vb&!sB+1!/`20=!/`2S!-l6'!sf$CO!-XmOQ!/^U'<O!-X-$Q!/^,'<O!-Xi3!#Ag-D=!#Je+!sc'SD>!#fD$!sC4{O2SD?O2Q6}QD=QD>!s+$?Q6~!s/$=!-Xf%D=O!-l&D!vv5!-l&&!tm,!-Xi/!$suRQ7IQ!/S^,E!+R?%O!&>BM!s+$!-O3M>Q!&>4$=u!/Od-!-O38=[!/OS'!v7$!/OM0=Q=d!/OM%D@!~}&CrQ6HQD;!zc0!%4v,D!%4vyQBVQ!%/]C9!t^$!%/]i!w%Jm!w%FG!w%BH!w%$A!w%-KQD:!vAH89Q!/<g7CO1fD!#>SN!{y$Q!t]$CO2SDB!s4'GO2!u%6K!u%$C!u%-NQD9!y+0!%2a,<!#@9'<O1fC!%2a/!#4i0!sc%!-fZ/DD!#4lPHp!#4lTSDE!/<d+<!-y<&DF!%4B+<O!/<F9!#4r%GQ!,hz'!sf,HO2SDIQ1SQ!sF4JO2SD!s'$KQ6}QDGQDH!s+$JQ6~!s/$G!#4x&GO!/<$I!w,0Q!/<$-!#4x$!-y|/D!$qW<!%0?I!%6V0!%%F4<G!$fL-SDM!%%=7!$x['!%%f0!%%$$SDN!#Oif!%$z$b!$2+$DOQ9SO3!#Of+8d!s7$SDP!$6B&DQ!#OiB!+l5D!/3S[9xQ8lO7SDR!sg+8oO8SDSO8O8SDT!$f~u!#ON%8r!#ON$DUf4!#Ou$5Vf4O2SDVO2Q8sQ!/1M$8Q8uO2SDWQ!/11'DX!#Of1!#Ol=!s+$!$f@+1}!#;d+!#LI%!s0$G!s0'!$_#2E!%47&jp+01kp+029!%$wc!#8=I!/1;B=[!/1;4DY!#6=3NO4SDZe!#6=,QQD8!#6=/!%;d,<O!#\a,!/}4+!sB+1!/1;0!#6=1[!#6=P!si$!#6=S\!/1;+!#5U+]!%=E+!#6=6!#_'+SD^Q!,w\'!sf,_O2SD`Q1SQ!sF4JO2SDaO2SDbQ6}QD^QD_!s+$aQ6~!s/$^!#6=&^O!/1;I!w,0Q!/1;-!#6=6c!#6=e!%?Y,!#5?m9:!#5?%d!#5?'!#51,!-Z1D!/0\C!+tZ,!#4C&f!#4C|9!$7q%Dgf4O2QDVO2SDhQ7LQ9@Q!#3~k!#3`&!#3~8!#4D&!#3~~!#3~?r!#3~E!//v2Di!#3~3QO4SDj!#3~,CsQD7!$Hn~!$HnC9w!%T7/SDk!#daH9y!s^2l!zAOSDm!z%-TQ9|!&a`$TQ5Tf3O2SDn!yc;SDo!#S'-!#EG+!#6:+f@!//nPT!#H;&RO2QDB!#H>4CsO4eSDp!x#-uQD6!$Mo~!$MoD!/4w,9DQ5>!%D15!sfK5I!#4a%q!$Mz`!/5&$Q9E!#~$&1bf1QChO!$Mu>!x/6!#M\,!/5%S!#MQ'Ct!#MQ6Cu!x9$r!#>:,UQD5!#>:/!%LO9A!%LO~!%LO%Q!#7,2!%223!/Z;%jO2SDsQB[!,]ON!%2>2<EO4f6!#Io,6!sI2!s6'53!sM/O!%2c66!t286!,^$%6O2!t,-8\!su3O4!#<nkB]!{3$!#K+19T!s7$!#siI!/X|~!/X|%rO2SDt!#nq'!s^?DtQ7CQ!/YQ'!u5-!%Mn`i2m4__x6!s4$!#77-!~/,!#t0&Z!#>C%uf5!#K`'!,H>$<NQ9@Q!%M<Ym!#`&-!#=~+!#>NA!%MC+!#>M0>!#>M~>Q2WQ=v!#\\C!/0l2Dv!#>E3UO4SDw!#>E-xQD4Q:2!#mO$p!#Jv&!u]&O2SDxQ2NQ:5O3SDy!#I:+6qQ!s@$O2SD!,0,%Dz!-mz&D{!#4^&!s{'=!s{2|!sD$T!vn,!%Ct'SD}!#4h;::!sx,A!sx2~!t[%E!,HT&D~!-m]1!s`+C!s`0!-mT6E1!#I58!#<62!/xCD!}b^G!#@n&E2!,yf1!#<JA7C!%Kf+!}VN!#HY-SQ7L!#AM%f1Q9!%EI<!%PT/!|C$!wK$3!s8-!w1'!#iv$4!|5SSE4!z'$|!t%&5Q6v!s4%!y=<E0Q!x0;!#:s5iQ7n!#:h%SE6!sE&8U!#:t+SE7!#:y42!#]]23!/EC:O!#BKf!/Xc+E8!#8nY7DQ!/CO~?!zp/9!uJB!#D%$G!-$r?!|I]9y!#:zG9yQ!-p`0O8SE:!#:rU!#Q{1bf0!%Fw'7Lf4O2Q!%`s$!#49$!%ah$bQ5Z!%xNL!%>_+E3!#:+5!||,fFp!%kn%2>!#ooTO3SE;!%Ev-!t/+DzO2SE<e!#Kx,TO2!#Fm&wO2O2SE=!#Fp3xO4SE>!#9e-|QD3QDyQ!#8q'!#8Y$!/'v&g03j>SE?!$@F+!/Rl0E@!'@{'1!&6h2EA!s\+f0!'`R+!sW<O!//;$O!$K&$4SEBQ3uQ!+tT$3E!/,Y+!t\'!s{,!tJ6C!u$-!#9_&>!#:A0ED!tc,SEE!tfJDSEF!tf&3H!tf3!si'EC!s[4G!#5uL!$PxC!/5VV<:!/5:1!$Pu;!uD%!v+,!/3n,!&9MP212I!v=81^!v=+eSEHQ3v!z5$!wS,Ig03j\SEJQ!%=I$EIQ3H!,y3$!w%+D!}`'SEK!s?/D!0}k%3EQEE!s]$!sM'Lg03k7!t92M!#:UO!#3`+!%i|,!#?][7D!-9p^E9!#971!xmB!#70-SEN!&0&V!-9e27J!-FD%Q82!/T,$!wN,!/cE/!#@:7!s+$!%cz%E3!#6<5!#6:,6!z7SO4O6!z;8!~v%EI!#3C=O!z]+SEPeQE@Q!zH,@Q5PO3SEQQ1!+cj&1dQEQ!s2%g03kW!#5z0!#AMS!~\3!-PIO9W!xDH!#;i&9!-hc$^f1!#E%5!/HU5!,0uO!wO'SER!wR2EAQ!w'0SeQE5Q!#;2,!sS2!#7r'Dz!#9?NSETe!sq,!#;c%{!#;n'!/J2'!sR%U!#;u3|O4SEV!#;u,!$8\+!#Na&D!s+$!#nt+Hp!#nd'!#N}'!$N:%SEW!#Ny&!#Nv/!s=$O2SEX!#?o$EX!#?o%Q!/@}'!#Ns'O2SEY!%gAK:!tq3!#dT/!tq+C!tq-!#A;$!tk&EZ!#Nr5!su-!#TN/!su+E!su-[!#B25Q!/A>H!yT&!vJ2!0Lf$SE!,GR%E\!vJ'!#R?+!to->!to+>!to-!$Rm+SE]Q!#DQ&!/@$'!sK%!$T4$E^!u7+0124!#x?&!sN-!$SQ$E_!sn%!tO&:;!sl/!t9&`!%pQR:!t70D!t7%a!uw&b!wj'aO!/B=6!sZ%!3Vv$!#SX6cQ::Q!we&SEd!ss'[!x_AG!vn+G!vn-G!u[+!t98!0p@&1!#Tb7!$Uqh!#ir$w!#i2$Ef!$U]$Eg!$ToU!#Lz%!#a`$!/P-$!s|&h!#ay+!sK%<I!-;k%H!0NYQ!#Kr,!$UD61`Q9!%=4$SEif2O2SEjQCe!{X%!wX%!#p&$!w:&DQBh!$UB$!#Ku?!$Tc6!x?0!xS,f<!0UkZ!}[$_!ym&kQ6v!s4%!{WHEbQEcQEdQEe!#y}5!%~r,!#U?-DM!$\_2!#U\-!s+$!#hP&3!#i\$!&759O4SEl!zJaG!#pV,!$4X$a!-Eh&0O2O3SEm!yb&!-sE'Eo!#D+B!tAG!'U-'Ep!#D{Z2!-F:G!#W4\8!%v>N8!%v>@!#`T]!#>H$[!/[F$E!#u;&SEr!sdAEq!#WB1SEs!%wj|1QDuO2Q!/u9$9\!&9y05O2SEtQ1TQ1`f5!%w_;Bh!sP%!,rW%Eu!#7B%SEv!#Hd1!#klN!#b>/G!#b>%!#8k6!#ID2!2g,/f@fH!%lI'@!#kq[3O6Q6qQE!&T#$SEwQ6v!s4%!#3uRQ!#:=;!#}1bHQ5?QEf!y~+x!|pC!$&T,!{M]Eh!t?+y!{?Bh!#_[3!#~0[2QEiO2SEzQ1TQ9Ef3O2SE{!zT,!#:Y%Wf4!#AJ'!s'$}!z_$|!#_e8!#~d5!#:X?@fD!0iG[3SE~O6i2n2H!#X7$n!s+$C!#Hd%!#B;1!$;7$F!1'$%F1!/Qv+=dQC~O2SF!#K0&D!sP$3!$#j4D2O4eQ!/Qq$CrO2SF4!&#?B!s^$!&#?'D<O3O4SF5eQF5Q!/Qg1>Q=[O3SF6!sV&D2!s/&!$^b'!$_\+!$`=&!$`O'CsQ:UO3SF7!%rP'F8O3SF9!&$40>Q=[QF9O4SF:eQF:Q!/P{1@!/P{$F;!/P{=@!/P{$F<!''Y$F=!sG6`O2SF>!/P{$F?!sG6gO2SF@!/P{$FA!sG6kO2SFB!/P{$FC!sG6pO2SFD!/P{$FE!sG6tO2SFF!/P{$FG!sG6wO2SFH!/P{$FI!sG6|O2SFJ!/P{$FK!sG532O2SFL!/P{$F!,u&%F!yw$OO2SFPO2SFQO2SFRO2SFSO2SFTO2SFU!/P{$VQ:YQF=QFUp!/Q1&F?QFTp!/Q1&FAQFSp!/Q1&FCQFRp!/Q1&FEQFQp!/Q1&FGQFP!/Q1$FIQFO!/Q1$FKQFN!/Q1$!tm$ft!/P~C!xi$Q!+/W'@!+/W%>>!+,;$>?!++d$FV!/N05F!%dt&FVQ!/N$4F>!sD-!/Mp3F@!sD,!/Mp4FB!sb-!/Mh3FD!sD-!/M`3FF!sD-!/MX3FH!sD-!/MP3FJ!sD-!/M@3FL!sD-!/M3AFWeQFWeQ;1QFV!vx%;6O3SFXeSFYQF!&1A$<Q1SQ!/FL$!/F0$!/El$!/EP$!/E4$!/Do$!/D3$!/CO7!#Rk$FZ!#>:+?!,Ri$2SF[O2SF\!s[1H!s[-]Q!$X~'?!/Be&F^O2SF_!s[1I!s[-`Q!$JD'!s[,aO2SFb!{y&cO2SFdO2SFeO2SFfO2SF!~`$hO2SFiO2SFjO2SF!~S$lO2SF!,nI$!/CBJ!-Mz'!,kd+!0uVP!t2HpQ!/=%1!t2PO4SFn!xS$?QFl!s/$!/=%JQ;wQ!/9N2A!uVuzQ!/6F2A!uWSo!uN$AQFkQ!/6FNQ;}Q!/4l6?!u[t!/'^'!/0K=:!tI%6!uqQp!uq$CQFjQ!/0K'!/,Cm!tc$>!tcSq!tc$EQFiQ!/,C'!/+4HQ<;Q!/#SC!$li$!tcSr!tc$GQFhQ!/#SW!-~x1!/L+sQ<AQ!-|/6!/HPRFs!u_$IQFgQ!-|/g!/=csQ<MQ!-o|6!,-4$Ft!-o|-?IO2QFt!-om+!3:A%!-om-bp+01dp!0]X-2;!-omQFu!vT$MQFf!s/$!-omJQ<TQ!-mp7:!vTuVQ!-ja7:!y7Sv!uX$QQF!/Na$!-jaJQ<YQ!-h-79!uau\Q!-dl79!uaSwQ:YQF\QFd!s/$ZQF[!{rQb!#jE+!#Wo%!s5'p+01g!upu_Q!-b63F!#jg,!tGWO4SFx!uv$_QFc!s/$]QF!'E5H<bQ!-_u,!%9=/p+01l!tVOSFy!tBG!#^/2!-_]9!#f=64!0ZZ$!1&i-Fz!s5/!#f{'8_f4!&mW&F{!#Z_B!$s&O<nO8SF|!&Lgj!#l_'<h!#X`$F}!%B^&5V!%B^%9\Q!-Y_&!#`6E!$d?/!%>b0!$q52F!&M9&k!#3p$!&M9P:YQFb!&Q6%F`QFap+01d!xrW!&Q90!$j^D!$ipD!-_&D!$w:,!-dn%F~!#fIsDhQ!-^w$7!-^w0!#eKV!xA0!x,'!}p-!$iZ2!xK+l!xK%9!xKP!-^~HQ<sQ>k!-[h$G!-W-%G0!-Xz9>k!-[h$G1!sO&1!sO>;O2SG!$a,$QG2!sO><O2SG3!sO&3!sO>=O2SG4!sO&4!sO>>O2SG5!sO&5!sO>?O2SG6!sO&6!sO>@O2SG!0BW%G7!-[h9>k!-[h$G8!sO&8!-Zn9>k!-[h$G9!sO&9Q!-[h8>k!-[h$G:!sO&:!sx>OO2SG;!sO&;!-[hEG<eQG<eQ=3Q>kQ=!t`$=eQG=Q!-W]:AO!+a:&!s0$C!s0'!+a:'AO1O1SG>!-W]&G?!t^&?!-TY0G!&Kq$!t2OG>!-WU/GA!t$&A!-VX0GB!t$X!-WU$GC!s{&C!s{2D!s{X!-WU$G!-ZY%GE!uz2F!#XV$GGO2SGHO2Q!-T2$!s~+f!-T9;!sI0SG!1DS%GI!-T@1G@eQ:YQGBQGHQ!-V<%E!t'BT!sI1SG!-Z`%G!-Z`0eQGB!t'%DQGGQ!-WA-A!-WAD!t'+!0?q%GK!t'3D!t'%F!-WA+G>!v-=!sB%SG!-[_%GL!v#3F!-WA=Q!-W<'C!+l6~!+l6XAO!+l60!s6-I!s6'!+l6P!zo=O4SGM!#fG$GN!-W9&G!4[V%GO!-W9BGN!-W9/G!4ZL%GP!-V]BGN!-W9&GQ!sZ&Q!sZG!-W9$G!-`1%GR!-W9;GSeQGSeQ=aQ>{Q=eO2SGTeSGUQGTQ:YQ!-R\'BQGNQ=mO4SGV!#AN%=oQ!-QPHQ=qQ!-O21B!#KEs=sQ!-Ld1!t2P!-Ld4GN!-Ld$GW!-QX%!sD$`QGW!-La/Q=w!v9$!-L\+Q=yQ!-LD'!vV%!-L1%!s1%!-L13GV!}:%Q!-L+'!s\$>1O4SGXeSGYQGX!&kFC5PQ!-Jz%GZ!&jj2DQ?7Q5iQ?8!&jj/C!&jj@!-EW/!4VZ,!4U23G[O1SG\Q!&k@^C!-C#&!&k@'CvQ!&k@7]Q2=QC}O2!sN't!s/'!-C|&CzQ!-BF$O3SG]!~\;O3SG^Q!&klCG_QF9!&kl7!s@$O4SG`O!&kl9!wP%!-35,Q!-30$?7!-30&G!&l0-G`!&l0G?;Q>lQG_O1SGb!&l0>Gb!zv$3HO3SGc!#q;%>qQ?<O3SGd!#Hr,!&eb5G_!&eb6!&g0';Q>v!tR&eO2!&ej0>y!s@&f!&l>I!#9[$F!#9[~!#9[XD!#9[1D!#9[1D!#9[SD!#9['D!#9['D!#DW-D!+~k$SGg!#9g%hQ!xT0!x7/!#|G$H!'wW%Gi!x@<EQGh!x@/!%~,,F!~k&E!%~,$Gj!xZ4GhQ!xR,Gh!sv&f!&p'N!&kFw!#PB,DQBw!#\b-SGk!%gN&GlQ1`Q2LQGlO1QGk!t|$!&kd=!|u,K!w?=?CO3SGm!w6<G!sd$_!&kx6!|P+K!vt-!&kx&!vt4!tZ'OQGb!&pZ,!tZ+3JQ?MO3SGn!tZ<H!sd$_!&l@6!&ph'O!tZ/!&l@%!tZ2!xH:!&lBw!x8%J!xH&x!s6,O2SGo!xH+!%lp&GpO1QGo!xH'!&l`:!#3o'K!#3o~!#3oXI!#3o1I!#3o1I!#3oSI!#3o'I!#3o'I!#3o-I!,3\-GqQGb!&t?,!yw+?GQ?UO3SGr!yw<KQ?Z!yw0Q!&tM4Z!yw/!&p7%!yw3!tH3!,vX&Of!xf$sO3SGt!tT<LQ?[!tT0\!&tg4[!tT/!&pk%!tT0!{K:!&pmw!xg%N!{K&y!s6,O2SGu!{K+!$qZ%QGvO1QGu!{K'!&q3:!v`0!,qu&Q!v`%wO3SGx!v`<OQ?c!v`0]!&uG4c!v`/!&qe%!v`1!sx/PQ?g!sx0d!&uG4g!sx/!,[{%!sx-Q!%|O=?o!%|O$Gy!wfeR!wf0R!wf+!s0$!&2Z0!s9$I!s0&!&2Z0!s7$SG!+I6&SG{!x+'{O1QG!+I>D2V!wq%!2ow-!%}0$G}!#5,:!w4'R!#55%S!#55~!#55XQ!#551Q!#551Q!#55SQ!#55'Q!#55'Q!#55-Q!#55/~!zE0o!&y~4v!zE/v!ve%!zE0!#An2U!#An%T!#An$H!'/T+=!,c=%!s@%O3SH1!,g|1!sS0!tO%@0!,dk,@0!sf%!,dkDV!tT&U!sH$!s|+!,dh&!s=%!yb'!,dh$H2QH1!&|@%3!,cB>X!t&&W!t&1!,c?%W!t%+!,c?0H!tt6W!sp&V!sp1!,c<&V!vG+4!&}t2!&{E$G^!,_G/G[O1SH5Q!,_@'H5O2SH6!,_@-H!sv$7!&~=3J!sv'!,[W0!ze%W!$4H,O2O1SH8Q!,[A'H8O2SH9!,[A-H8O3SH:!&~s2!}=%Z!}=~!}=ZX!}=2X!}=2X!}=TX!}=+X!}=+X!}=/X!}=/H;!wD&!'&+M!vk%[!vk~!vkZY!vk2Y!vk2Y!vkTY!vk+Y!vk+Y!vk/Y!vk0<!vk'!',=,!$nU4!sq$!to'!#:G'Y!#:X,>!{Q%=!',r+H=!,Yw0H=!',o4!w^%\!w^~!w^ZZ!w^2Z!w^2Z!w^TZ!w^+Z!w^+Z!w^/Z!w^0>!w^'B!#3i0!w[-Z!w[+Z!w[-Z!w[+O1SH?Q!,YW'H?!,YW0H?O3g03l7SH@f!tg$\p!|3$2DQC!#@H&!,1p$H!u8%p!'1_,!,QZ,!5't%!,T1$oQ!,ZL$XO2f=!,T18!,Sv4!,Sh'!,SZ'!,SL'@WQ5!,Tg1KO!,Tg%HB!sB337!sB&!s[4Y!s?'!,T+$!s$1SHC!#S0$O6SHD!uS3`O2Q!,Sq$k!uS&`!uS%!,Sq0!sj/E!sj'!w{4[!w{+[!w{-[!w{+SHFO!,Jw22DQC!sP'\!#9K&G!#;|&SHH!,J~2HFQHA!,JpJ!%$S4a!tr+a!tr-a!tr-I!3@u$HJ!#id%HIO2Q4!$jR$!$zu6c!sx+c!sx-c!#3F1!$zu0H!29f$!s%$!&JLZEhQ5MQE!%Z+&!&JL\!uF%!,LS%!u$$EjO!&J[>!uh0!u|,!#meN!s+$IO8SHL!z6&VO2SHMf0O6f4!yx1!y\'!%Au-HNO1SHO!yc2!,Q/-!yi0!yf,P!yf4N!s]6!~y&Q!y~KHJQHKQ@fQ@hf0!ss3!xy$!v9%SHR!v<O!v9%@UO2SHSf3O6f2!v9,6qQHF!zj&TO1QHH!%,7%HF!xJ'<Q2!%[Z$!|`+4QHLQHTQ6v!sc%!uTN!zoH!$6-8!$nwf!$nJH!+\=eEzQ!$n6$!$mq+!+\=I!|'?f\f`!1@7X!xs&WO2SHUf1!&DlI!wzd!$tHEB~!$s/&HV!xOD!,UJf!&Xi'SH!1r|ACd!'Eu1!$tH_CfO2SHXQDnQ!#{K'CiO2SH!&eb$i!#?z$!y9P!#924!y9Y!x|W!%5`zDq!1`p$HZ!%4\+Cb!1m%-!%5]ODQHZ!%'N$CbO!%59mC0f0!$GM$9]f!0,D$1!/O[%2DQChf1O2SH[O2QB_!xC-!%5,E!xC5!xa,fX!~^V@Q!&sZDfGQ!,Vq$!,LJ%@wO3SH\!#a%d!'C64!uC%!s0$DQC3!s6,O2SH]Q!'%>+!sO,H]!#`b+!,Ug7I!,#>7H^!#`\6!v+GH!,LT1AO3SH!3HHe!'D\4!u[%^!v+&4!s6,O2SH`!v+4^O1QH!-O|0@|O2SH!#hy5!u_Fp!'B_$<p!'Da$!ub,b!ube_!ub0_!ub+!s0$!#fk0!,nT1!#fk-!s7$SHc!#fk&Hd!v'%QHdO1QHcO!#fkCc!y29eO!#z9;!y-=J!,K|1!vJ$f!vJe!'H}4!ut%`!y-&5!s6,O2SHg!y-4`O1QHg!v'AfL!v$9h!v$/!us>K!,M:0A<O3SHi!use!'Ix4!uJ%a!us&7!s6,O2SHj!us4aO1QHj!us,!,T|1AAQ!,X@5Hk!um,!|8Je!|8&d!xl/!&jiec!uw0!#8?/!|83!#MC0!|80!s7$SHm!|8+n!|8'nO1QHm!|8Eg!y69o!|8;!y:6M!,M,0AHO3SH!'GB_!u='!ut'!u?/!,UR7O!u<9qO!#{E&!u#0!,W-&!,R'%AMO3SHr!u#Z!'R5,!'PV4!u9%d!{;&8!s6,O2SHs!{;4dO1QHs!ub-!,Tz3!,X,5HtO!#8EJi!{3&h!{3/u!{3e!'Mr4!uF%g!uo&;!s6,O2SHv!zm+w!zm'wO1QHv!zmEk!xW9x!zm:!xf1P!xf&g!xf&XO3SH!#{%Z4!zg$w!x',g!u92!,T\1!,TS$S!u69z!ze%!tUV!'UJ,!'Sp4!tg%h!wL&:!s6,O2SH{!z=4hO1QH{!u8-!,T70AaQ!,V\5H|!z;Jm!z;&l!z;/!'Okek!um0k!um+k!#6H4k!#6H'k!#6H2!s7$SH~!zY'I0!zY&I0O1QH~!zYEo!xI8I1!#6H:!ukU!'Wt,j!uk0j!uk+j!uk5j!uk+j!uk3!s7$SI2!xx4jO1QI2!xx-!,TH0!,T?$W!ug93!sW$!,T#0AnQ!,Tg2SI4!yO9!'WWx!uN%o!{q&<!s6,O2SI!,sj&SI6!xd'6O1QI!,sr&!'Wu6!'Yn&!u]0uQ2Rf[!v65SI7Q!,RRH4!,RR%3!|4-I8!v0d32!v0/32!v0'!s0%!yG0!s9%I!s0&!yG0!s7%SI!,t1&SI!&;R%QI:O1QI9!|4D36!yK9;!w#5!,RmB!4Ho%3!4Ho%A|O3SI<!vHe!4FY/3!4FY'!s0%!vH1!4I#'31!vH3!s7$SI=!vH+>!vH'>O1QI=!vH,!,R_1!,RV'!4E\8I?!vH,!,RV832!v7&!,o&%I@QB5O3SIA!v:Z!'^'+30!v:00!v:+0!v:50!v:+0!v:3!s7$SI!/@8&SI!'O/&ICO1QI!/@@%SID!v=$!,RH0!,R?'4!|t7EO2SIFO2Q!,R:$I@!#>:'Z!#>:$!v3&QB5fJf9O6SIGQ:YQIDQIF!,R:'IE!,R:13KQ1!,R425!,R4/Tf1QB@f1QHC!,R/1QBAO!&K$$!,Qy+IH!$fW&!s9$!'`~~!'`~~!'`~-!'`x~!'`x~!'`xm!#A$3@!+LI,O5SII!#7u%J!#;#d>!#;#/>!#;#'>O1QC!,q#&SIK!|g'K!s>$!#@SD!,f9$IL!#3~4M!#;I6eQ3{QCW!'b0$C!0m-N!#mrW!#mEf!#lpE!#rnh!#lf'HYQ1bQCi!#rnP!&aG1H!s0&f<f@!,P&YCXQCVQCW!&2W1IN!'dL6Q1TQCPQCOO2QCSQCUQ!'Uj'CYQ!'UT'C\Q!'TN%!'SYO!&Qz>!#mED5E!%op$IOQ5MQIO!$$XM!tN&!u3%2DQ5S!{W%PQIP!{Z$!wU+f!'Ky-!#kq'O!';AO!'O;'!'O0R!&#Y~!,El,<IO3SIQ!&af$!vq%RQ7C!vq-!|}B!tA@IO!sr$R!#qyO!xB&!s['!'VIdTQH[QIP!#qb$!%:@$2!#q{$Du!'M\$!x|-Y!%:f&1`Q<!+,Y$f3O!'UuL!}g%!%5D1!y\5!'Uu\!'RQOQQ!'R4-VQ!'OM+VQ!'OMx!'Nz$CqQC\!#9b%!'NrE!'NbR!'NQ'!'N54!%m0'!'L~-!'NG$C~QD1O4SIS!$r7'3SITO3SIUO3SIVO3SIWO3SIXO3SIYO3SIZO3SI[O3SI\O3SI]Q!'Dw1I\Q!'A-1I[Q!'?=1IZ!'?=ZDDQDEQ!'=\8DIQDKQ!';Kg!&\y1DsQ8Z!&pc&E7O3SI^!%@uM!~;@!3I3$!2x@+I_!#3g_!,/,$!&]++I`!su+DTO8SIa!&$vtTQ8r!&Ik$bf5Q5YO2SIb!1HP$!s+$Tf5!%G$%1Sf9!s6$!1?0'!sH%bf5!#>H/SIc!#3d1!s;$d!#3s@!s+$!'9|aB!&ZG$!'+~-;!#4CN!&mW5DYeQ!'8h2IY!'8hZD[QD\Q!'7/8D`QDbQ!'4vg!{h598!&yM3SIe!{mk!3>a$!{m-!&vlC!{@/fO8SIg!{@w9>f4O2SIhQI!&BG%f!zv-T!,%>$O2Q!zo9i!zo^H!zo@I!zo~DieQ!'3Y2IXQ!'-j1IWQ!'%i1IV!'%i~!'%iO9ZQ9^!&el$!vq,!v],!t[+!&el_!vU3veQ!&wi2IU!&e&2D}QE4Q!&p<d!}]/!&p+'!}f/!,7U1!2sx'8SO3Q8!2VG%!3_23!~-+!&A9b@!t=$dQ5D!$9,$!s7%En!3#{/Ij!#;3_Em!t$$!,IK'Ik!suC!&q[[!$AH@vQ!1sL/9xO7SI!#S}+!&n{$!&>av!#I5$Y!$<2&Du!$<2$SImQ1TQ<!$z+$In!$Aq$!,QT$!$Ak$|f5O2f8!s7%!&?+,!'xQ$!#5&$!&?32B!1>0$QBi!&7H8!s+5!#5LF22!#=3-H!}c=!~$,f:!#5M%!%sk$>!#5HTO3SIo!&\S'E<eQE=eQ!&ox2IT!}t3!&nI-!&lm-EGQEHQEIQEJQEKQELQ!&gv[1!#<q97iQ9v!'7@<!}fE!|{E!|NE!{;-!|NQE9Q<L!#RO,!&hE$!{ydB!,MU:sQImQInQ1SQ9g!&G^&9}f9O!&hj/<O!{+@!z~D!s+$!2|'+!{/W!{,`4O6Q!&hh&RO6Q!&do%!{B/TeQEUeQ!&cE/!#OW+Q:2QF0!&bm4F1!~J%F!4DG&!&cn5=!u^+!+9L$!uM%!+9X+SIp!&c$M!&B0-C!#ot$q!%r'$!t`%Iq!&]v=!&bU%!&bAo!u4$O2SIr!v%%Ir!v%'!~m%!&`y%T!&ai$E`!tM+!&aW,!&b5%TQE^f!&a'P!&K[7!#^Bt!#]#$!#^H4<I!&^0+!4,I-!#]HHEq!s|$!&_$,IQ!sl$!'Jr-!#]\dIP!zN&:J!#]-$!#Pc%TQ2DQ:D!/2H%Q2D!3>~%!$Uq2!#]I;!{;$!&Jm/!y~&!&Qt0!&^[\EwQE~O6Q!&^X]Q!#8z@!3|{'!#8z5!%w;-Fz!&^u18^O4SIs!yllEn!yV/SIt!#C&Co!#DCf!'4b'Iu!t?D!&^j+!&Zk\!zZ6H[O2SIv!#B[$Du!zX%<O!,mR$bf4!&ZQ$!&Y}T!#e''!&RY1!z`7f@fDfH!%x`N!zf/!,R3'!&R^'TQF1QEX!,R9%F3QF!'Ro5ISO4eQ!&QxRI]O3O4SIweQIw!&Qx%!&Qh'ISQF8O3SIx!&Q'5IxO4SIyeQIyQ!&Fn-FmQ!&AM-!&?$-!&<A-!&:h-!&97-!&6b-!&3@-!&0i-!&-:-!&'E7!&&+Y!%|5+!&%-D!#aiD!#Xz,F|O8SIz!&%-kTQ<h!{8,5Y!'s\%!{\$4!&H~$I{!{B5SI|!#BDE!&%:QCfG!&%<,!%{oP!&%<o!,db4<l!#^|5}!#^|M!#^OOF~O8SI!&%>t!#^E$9@QDWQ!xD8J!#GbM!&%CZ!xT&!&%E%:!xTP!&%E=!%{N&!%{C%!%m,$!%h]K!,TI%J1!%h]h!%h/aD0Q!%h/ND0O2Q!%gc?J!zv$!%gc@J3QIx!%gc7!s@$O4SJ4O!%gc9!vV%!%gG/J4!%gGMJ3O1SJ5!%gG>J!'\J$3HO3SJ6Q!%g9BJ3!%g9D!tD%7!%Gq'!%g9+!s@%8!%g9IGhQ!u20J6Q!%cfB!tm-!%cL8!te,!%cL&!t]:!#{:8!%cL~!%cL%!+\f'!%cL$J!$G$'J!$G$&J:O1QJ!$G$&!%cLG!vf4!%c>A!xU/!%c>7!xM-!%c>%!vf4!tL'OQJ5!%c>,J6Q!%c0B!tL/!%c07!tL-!%c0%!tL2!x+:!%c0~!%c0$!x++!%c0$J;!x++<!x+'<O1QJ;!x+'!%c0=GqQJ5!%_w,J6Q!%_iB!vX/!%_i7!vX-!%_i%!vX3!t:,!%_OA!t:/!%_O7!t:-!%_O%!t:0!wj:!%_O~!%_O$!wj+!%_O$J!$MP'J!$MP&J>O1QJ!$MP&!%_O>J6Q!%_5B!vF/!%_57!vF-!%_5%!vF1!%_53!sx/!%_57!sx-!%_5%!sx-!w>9!%_#~!%_#&f!s6,O2SJ!/G,&SJ@!w>'@O1QJ!/G5&!%^,FG~!v+0!%Zt7!v+-!%Zt%!v+/!%XZ-H3Q!%V~:J2!%V~+!%Vv$H6O6Q!%V]:J2!%V]+!%V@$H9O6Q!%V#4!%Rn$J2!%RnN!%O]$J2!%O]2!#a1-!%OP%!%O?$JA!%O?+JA!%O?0JA!%O?4!%L-$J2!/~W5!t+%!6S<$1SJB!%Kh+JB!%Kh0JBO3Q!%Kc4!xt+!%?h$J!%Ma$p!%Kc+HDQ!%HP-!tE/!sY&DO!%H25!s~+!%H2&JE!$S:&SJF!%AJ2JDQJC!%H2M!tT/!$xx$JG!%@$$JH!#dJ%JG!%Gl1!sZ/c!wU,!%GN0J!5,p$!$F#\Eq!$Eqc7\f1O2!$En<c!$En\!%G&%JJQ!%Fx1HOQ!%F$7!%EhLJHQJIQ!%EEQ!%E;7JD!x9&KO1QJ!+ag&JD!vC'!%E;'!yi+4QJJQJKQ6v!sc%!u#N!#PG-E7!x]+!#b9D!#aYD!#`bO!#t@:!'=@G!$Qk1!#aNaIvQ!2\e$2O2SJL!-C+$5YO2SJ!3Ao$!|`$2DQ1`f3f3!+vG$SJN!#n?$JN!$RM8!#Sv=!#aa'!%:g9!#aa,Xf`fdO7SJO!uG$!%FXR!%FNM!y5~!y5m!$'w@B!$O9/SJP!#j-G>!ybrJLQ!yN29]!yH%QO2SJRQ1TQJQ!%FO8!yK>Q!xqU!xfT!$WT[!%D}&!$3#%8!$2n$3Q7CQ!4{^+!#8iL!$-v$0Q!$Q|$!%Do$5V!vL$!#8m-!#\v,!#;++!vCS!%D0:!%Cf~!%Cf%!#>r'!%Cf$JS!$z=3]O1QJ!6$b&!%C8N!%Bn~!%Bn%!u4+!%Bn$JT!u44^O1QJ!0x:&!%BcL!%B>~!%B>&f!s6,O2SJ!/^b&SJV!#J&&VO1QJU!u3'!%AGI!%@}~!%@}%!u1+!%@}$JW!w=4`O1QJW!u0'!%@O<!%@,~!%@,%!t{+!#F3%X!t{4aO1QJX!t{'!%?]C!%?8~!%?8&f!#3U-SJY!y2+Z!y2'ZO1QJY!u''!%>A@!%=w`!tB'!tn'!tD,!%=I'!%=#~!%=#%!v1+!%=#$J[!x54dO1QJ!,-=&!%<W<!%<2~!%<2%!tz+!%<2$J\!x,+]!x,']O1QJ!$`F&!%;Y;!%;7`!t<'!th'!t>,!%:a~!%:a&!u{+!%:a$J^!ww4hO1QJ^!tb'!%:99!%9l~!%9l&f!s6,O2SJ!$wy'J`!wu'`O1QJ!$wy&!%8u~!%8u=f!s6,O2SJa!vn4jO1QJa!ts'!%8%&!%7a~!%7aA!u%+!%7a$Jb!vw+c!vw'cO1QJb!u&&!%7a>!%7;:!%6n~!%6n&f!s6,O2SJd!u=+e!u='eO1QJd!wA'!%5wD!%5R~!%5R&f!s6,O2SJ!/Q;&SJg!u+'!~s$!/QC&!%4[4!%43~!%43&f!s6,O2SJ!/nD&SJi!ts'iO1QJ!/nL%SJjQIFO2Q!%2h$!s4$f5Q!%1Yf0!%1Y~!%1Y~!%1Y~!%1Y~!%1YC!%11~>O1QC!#:0&SJk!z''k!s>$!{x'!%0U=V!%0U%V!%#RS!#Wy~!#WyY!#WLE!#^0v!#WL'JRQ1bQJQ!#]\\!+pk1L!s0'!#]\+8f@fD!-d/O2O6Q!%0~8!,nLIo2C!yL%o!%1['D!tj&6O1O2!$S=%!$@q'8!&>M%9!&>M~!&>MX7O!&>M0!s6-I!s6'!&>MP7O!&>M&!s0$C!s0'!&>M'7!&l1%Jl!&>P$JmO3SJn!%$MY!,P:-CtO4SJo!%$%,JpO3SJqO3SJrO3SJsO3SJtO3SJu!$n8+8!,M9/7!y~+7!$n:,!sB,1!,M908!,M9a>O!,M9Y7!,M937!,M9:!,o~$JvQ!'K}'!sc'SJw!#JP$!sC4{O2SJx!,M9$JvQJw!s+$xQ6~!s/$v!,0$%JvO!,M9I!vv0!,M9/!tm$!,M9n@!'KK$aO!,M9}9Q!&9i$!4JD%9O2SJy!,MDA8<O!,I988QJm!,M<$!#3A%JnQ6HQJt!zc0!,M9,!/R`&!,M9~!,M9;4!t^$!,M9~!,M9$!w%'Jy!,M9A8=!vv@H!vv1KQJs!v6H!,M-:>O1f!'g2P!'}r$Jm!,M-$Jz!s4'!,M-2!t~%K!t~1NQJr!xv0!%4l,7!#;e'7!/RR-!sB+1!,M'0!#4[]Hp!#4[Y!tZ+8C!#4[%!s8-!,Lz5!#4[%{Q!'rZ'!sc'SJ|!#4[%!sC3JO2SJ}!#4[%{QJ|!s+$}Q6~!s/${!#4[&{O!,LtI!vv0!,Lt/!#4[$!,=]-!vf<!%/bL!%8'lDO!%/<0J~!#DR'!%7/x!,I]%!%6$Z@O!$Ng&!s0$G!s0'!$T[2@O1f9fAp!'fK/4!%-7c!#4+I!,I$B5l!,I$3!~44N!~41QQJq!~40!%78,7!v3+7!/W9,!sB,1!,Hz0!~4^!sf$!~4W!tZ+!~4+!s8-!,Hq5!~4%K!5Rf,!~4+K1!~4%!sC4JO2SK2!~4%K0QK1!s+$2Q6~!s/$!5S$&K!5S$K!vv0!,Hk/!~4y!%:JkDd!~41K3!~4,!%9{w!,GN$SK4Q!%9HZ@!}q/!~79!~U'!~7~!~7Cr!~7FP!~7BQ!~70CsQJ!'I-HDmQ!,D4,!+[v/!}O,f;!,D4UJm!,D4$Jz!t}5Cs!t}0!#MD+!#X>P!&PaqEfQ7!/vH6!s[@!-jq$!s[+!%aWX1TQ!+X8$Q1T!--A%!{W;!wrD7!wrYCt!wr:Jo!+C%+JnO2!$o|:!sS$!$o|'JuO3O4SK5eQK!+Bv'!sF'JoQF7O3SK6!$o|09Q5lQK6O4SK7eQK7Q!+B%1;!&`2$K8!+B%=;!+B%$K9!+B%$K:!sG6`O2SK;!+B%$K<!sG6gO2SK=!+B%$K>!sG6kO2SK?!+B%$K@!sG6pO2SKA!+B%$KB!sG6tO2SKC!+B%$KD!sG6wO2SKE!+B%$KF!sG6|O2SKG!+B%$KH!sG532O2SKI!+B%$KJ!'_V$KKO2SKLO2SKMO2SKNO2SKOO2SKPO2SKQO2SKR!+B%$QQ:YQK:QKRp+01M!s4$<QKQp+01I!s4$>QKPp+01E!s4$@QKOp+01A!s4$BQKNf|!s1$DQKMfx!s1$FQKLft!s1$HQKKfp!s1$JQ4mfo!+A~C!xf$Q7U!xe1K!$S^&7T!+AX5K;!sD-!+AX3K=!sD,!+AX4K?!sb-!+AX3KA!sD-!+AX3KC!sD-!+AX3KE!sD-!+AX3KG!sD-!+AX3KI!sD-!+AXAKSeQKSeQ;1Q7T!y+%;6O3SKTeQKTQ:!+AUi!-Ep$KU!#Z\+:!+AU&K!}g$W!s[1H!s[-X!#M\+:!+@x&KYO2SKZ!s[1I!s[-[!#C'+!s[,\O2SK]!{M&^O2SK_O2SK!~K$aO2SKbO2SKcO2SKdO2SKeO2SKfO2SKgO2Q!+ARa!+3Nt!+AR4!t2P!/M8%?QKg!s/$!+AO^!+8]t!+AO5<!uTVAQKfQ!+ALf!+5#u!+ALE!6Dn%6!unTCQ!3ET$!+AIs!4@9V!t`$EQKdQ!+AFv!#`v$!t`VGQK!4N2$!+ACb!4;js!+AC:7!{hVIQK!4K{$!+A@c!4+\s!+A@:!'{m$Kh!+A@-G>O2QKh!+A@+!sK$!+A@0]p+01_p!424-26!+A@P!vQ$MQK!/_s$!+A=c!4#bs!+A=;5!y1VQQK`!s/$!+A:c4!u^u!+A:94!u^UKWQK_!s/$UQKV!{iP!/jQ-p!809$!u^s!+A$5!8ce$!tG]!um&ZQK^!s/$XQKY!t[I!+@}/A!#PN'!tS&!+Cvs!%=t_!#gZ-!%=Mn!+?G%!%<vTA!#Sl'A!#gA5A!%W|'!#\'$5!%<vTK]!%<v%K[QK\p+01_!w+W1sQ!%<PO!#`U-!%<%tK4Q!%;cZ!z_0!0BmB!wA%!0Bj%!%;ck1!+8w0:v!+>&$K!%g8%Ki!+;<9:v!+>&$K!/x2%Kj!sO>;O2SKk!sO&k!sO><O2SKl!sO&l!sO>=O2SKm!sO&m!sO>>O2SKn!sO&n!sO>?O2SKo!sO&o!sO>@O2SKp!sO&p!+>&9:v!+>&$Kq!sO&q!+=09:v!+>&$K!%\z%Kr!+>&9:v!+>&$Ks!sO&s!sx>OO2SKt!sO&t!+>&EKueQKueQ=3Q:v!+>&$KveQKvQ!+>&:<O!$3F&!s0$C!s0'=b!+=s&K!3xN%Kw!+:w0K!$Lg$!s{S!+=s,K!3xV%Ky!+<v0Kz!t$X!+=s$K!3xY%K{!s{2|!s{X!+=s$K!3x\%K}!uz2~!#Tt$L0O2SL1O!+=s0<!+=sD!sI&SL!xp$bQL2!+:r1KxeQ:YQKzQL1Q!+=s-<!+=sD!t'+!+HE%L3!+<n1Kz!t'%|QL0Q!+=s-<!+=sD!t'+!+Hy%L4!t'3|!t'%~!3n6,b!v-=!sB%SL!+IG%L5!v#3~!+=sA=d!+:k&L!+Ib%L6!3j~Cd!+:k/L!+Ir%L7!3jJCd!+:k&L!+I}%L8!sZG!+:k$L!+J0%L9!+:k;L:eQL:eQ=aQ<t!+:k$L;eQL;Q!+:h-=Q=dQ;5!3\Q&j!7I>%=kO3SL<!3ex$L=O4SL>!3ex0nO2SL?Q!3ed~!3ed\!7ez%mO2!%hZPLSL!0UD&!3el0!sq$!#ng4LSLA!#^Z/!50~s!+=`5!5,uQ!yX,!3cF%d!$;D$LB!uL&!sD$`QLB!+=`3=dQL<!+=`,!3c9&L=O3SLC!+=n+!y\$!3c/'!sE%D!3c/%dQLD!+=|4L>!+=|2!%aa&=~QL=Q>!{L$EO4SLFeQLF!+>/G6O3O3SLG!%TP+LEp+02?Q=YQ5iQ=Z!%TP/>!%TP%6ZQ3?O1SL!3Z|-!%TX+!7SA%!8Li$L!%T/&!0&0Y9Q!%Te16P!s/'!s\'6C!s/&CtQ>K!$I<:O3O3!%T`1!3Mn$L<Q!3Mn+LJ!%Ts/XO9SLKQK6!%Ts7!s@$O4SLL!%Ts:!vy%!+=X4=YO2QLEO5!%U4,LL!%U4GFVQ>lQLKO1SLM!%U4>LM!zk$3HO3SLN!#m8%>qQ!&_]2Q!%E:-?QFVQLK!%B4'II!%Oh3FVQ>v!tO&OO!%B<%!,03$?Q>y!s@&P!%U?I>kQ!u=0LN!0+YC!tm-!0+Y8!te,!0+Q&!t]:!$Z]8!&e83C!{f&B!&e8$L!2w}$Q1!$[&Xp+02A!&dN@Ef1O2SLR!wo1!u0-!$Zt,SLSf!%UG,GN!vn4!xh+!sw3!vy0B!sa$!vy,LQ!%Y:4N!vy-GN!s\%!vy4!tW&?9QLM!%UR,LNQ!3?'0!tL0C!sV$!tL,!0+l,!%UR'9!tL-!0+l&!tL2!x?JG!x?&F!x?&T!x?dE!x?AI!x?%U!x?IV!%UZ%hQLM!%UZ,!x9+?GQ!sq3!vk0FQ?F!x90T!%Ue4F!vk/F!s\%!vk3!tE3LQ!36|2Q!%\+3!x2/?!%Up4K!tE/!%\+%!tE0!x0JK!x0&J!x0&W!x0dI!x0;?X!w|G!%Ui$!vJ,!+6:&!'FX5!vS0JQGq!wr0W!%U}3Gq!},/q!s\%!vS1!%[S3!wM/Q!%U}4Z!wM/!%[S%!sx-!wKJO!wK&N!wK&X!wKdM!wK;Gw!wKJ!u}+M!$br%N!$br~!$brXLO!$br0!s6-I!s6'!$brPL!#SV'L!#SV'L!$br-L!'zA,!z,0X!%Y+4b!y3/b!vb%!y30!%]f2=Q2W!#D@%Y!y-&!sP$SLZ!2uf2!s[2!%^C$LH!t=+!%^C%!+4h9!%^0,>Q!t:%!2vz&!y3%ef0O1QLZ!2r8-3@QLY!$G3%3?O!3aW1@!2r&'LYO!2r&/L[!z=&@vQLYO3SL\!%PH%LYQ!+5G'!2pT,!+50%!2pS&!uo$Df1Q3@f0O6!sV'!2tN+?Q3@p!2tN,!'6z>H0!|jdS!#:A@!';n7!|s5f@!'5F5!%_b,A!1`v,L]!u$aR!'4%%!'0j3!+@n4!tw,!wI%!'3x'!wf/!w6&!wg'!tiY!sh$!w}$O;SL!6&x/f!,Yb%L_!$>_$L!'Ep1u!w1&!1r{5SLaO2SLbO2f0Q:YQL^QL!}1$P!s4$`QLa!%W]&!si$S!+'@-eQL_f8!+'99!+'#EHB!+&:/SL!']R$2O6!u6%f:!'3>&Lc!'3>-!w7$!'36'!s$'!|M$!$}~~!$}~~!$}~O!/c%\p!&b4$!/a%9SLde!s2$o!$wZK!sU$l!&wbL!uF9!0/+\4@O;Q!8\j8ei2p3Hlt!s6$p!$yG&!%/f&!8gb$!$yG20!#=S%1!#=S~!#=SW!8]q$!#=3<!#=/0!8_4$E!s0+C!s0'!#=/&1o!+8J-LeO3SLf!$xx6!/Ih-GO4SLg!$xT,LhO3SL!7NN,0!$x@-1!%:='1oO1f9!$x@-!t[%!$x@00!$x@a6!$x@Y!tZ$!$x@/!s8&!$x@4!8bz%LjQ!$DE&!sc+SLk!#G7$!sC4{O2SLl!$_U$LjQLk!s+$lQ6~!s/$j!$_U%Lj!$x@I!vv1!$x@-!tm%!$x@n8!$&f$YO!$x@}!+?P&!+B|'2!#Ga~!#GaX0!}4O!8h4$E!s0+C!s0'!#G='0!}40m!#fg%n!/IKDLm!/IK>0QLe!${5/LfQ6HQLh!}X0!${5,7!${5z7~Q!7bF?!&>2$1!7bF~!ym'Ln!/I?DLm!/I?>!vu%H!vu0!#5^+!v:H!~1%!%eA>!$`kU5E!&R~/!#q8I[!s[0!$0+H!u6&1T!'>Q%Q1T!&Z4%!#py3:!#76-!%8],!$EIP!$`R$Le!w]$!s1'CO2!w^5Lg!$`Z+Lf!$`Z&!$_g+!sK$!$`R'LiO3O4SLoeQLo!,|J21QLm!+I?$5dQLgQ:TO3SLp!$`_01QLmQLpO4SLqeQLqQ!$`_13!$`_$Lr!$`_=3!#H~%s!#H~%t!sG6`O2SLu!$`_$Lv!sG6gO2SLw!$`_$Lx!sG6kO2SLy!$`_$Lz!sG6pO2SL{!$`_$L|!sG6tO2SL}!$`_$L~!sG6wO2SM0!$`_$M1!sG6|O2SM!:/T$SM!u~632O2SM4!$`_$M5!$&B$M6O2SM7O2SM8O2SM9O2SM:O2SM;O2SM<O2SM=!$`_$IQ:YQLtQM=p!$`C&LvQM<p!$`C&LxQM;!$`C$LzQM:!$`C$L|QM9!$`C$L~QM8!$`C$M1QM7fl!s1$3QM6fh!s1$5Q4mfg!$`YC!x`$!#:c+3!#:c~!#:cX1!#:cO1!#:c'1!#:c'1!#:c-1!#:c-M>!,~$5Ls!v1&M>!$cN5Lu!sD-!$cN3Lw!sD,!$cN4Ly!sb-!$cN3L{!sD-!$cN3L}!sD-!$cN3M0!sD-!$cN3M2!sD-!$cN3M4!sD-!$cNAM?eQM?eQ;1QM>!yG%;6O3SM@eQM@Q!$cNj2O1O2SMA!#Ej'22!$cN&MBO2SMC!}&&DO2SMEO2SMFO2SMGO2SMHO2SMIO2SMJO2SMK!$b2d3O!$_]s!$b23!t2P!$b2'MKQ!$b2b!$Pbt!$b25!$P]U;AQMJQ!$b2f2!uXt!$b2E1m!tI%!$b2VMIQ!$b2u!t`%1!$b2WMHQ!$b2u!#Gv$0!$b2WMGQ!$b2e1o!y2u!$b27!t7Q!$b2'MFQ!$b2f1n!u]u!$b28!6Rk$ML!$b2-7RO2QML!$b2+9!$b24Up+01Wp+01Xp+01Y!u'%<!vQTMQMEQ!$b2f1m!vQu!$b28!t8Q!$b2'MDQ!$b2f!,v[P!t8I!$b28!t8Q!u^%MC!$C^%MAQMB!{iQ!#>y&9O!,|C/9!t[%Z!umu!$bA59!$bA,!tGW!$Xd;!#Ak/!5O_'4!#I5~!#I5X2!#I5O2!#I5'2!#I5'2!#I5-2!#I5/M!$[M$M!&Ew%MN!$X_9MM!$[M$M!,a=%MO!sO>;O2SM!,a,%MP!sO><O2SM!,`z%MQ!sO>=O2SM!,`o%MR!sO>>O2SMS!sO&S!sO>?O2SMT!sO&T!sO>@O2SM!5B6%MU!$[M9MM!$[M$M!5AZ%MV!$ZS9MM!$[M$M!5A4%MW!$[M&!#JN:XeQMXeQ=3QMMQ!4lA$!4ucv!4m+8SMYO2SMZeQMZQ!$[h:4!z1+4!z1+4!z1/4!#:q$!5@,%6SM!-wY%M!5@,0SM]!t+$!t2OM!5@N-6SM!5?r%M!5?r0SM_!t$X!$[w$M`!s{&`!s{2a!s{X!$[w$Mb!s{&b!uz2c!#NW%dO2SMeO!$[w04!$[wD!sI&SMf!t/&f!$Xv1M]eQ:YQM_QMeQ!$[w-4!$[wD!t'+!0JE%Mg!$Zr1M_!t'%aQMdQ!$[w-4!$[wD!t'+h!t'&h!t'3a!t'%c!$[w+M[!v-=!sB%SM!$iY%Mi!v#3c!,rlG6!#8a~!#8aX4!#8aO!zK=!#8U'j!$^X&M!$l+%Mk!$^XBMj!$^X/M!$l<%Ml!$]|BMj!$^X&M!$lG%Mm!sZG!$^X$M!$lR%Mn!$^X;MoeQMoeQ!5JS'5!x0~!x0Z3!x0P3!x0+3!x0+3!#6`-3!$;v-=eO2SMpeQMpQ!$aB-5QMjQL=O4SMq!#DC%!$`pKQL@Q!$^J1!%+at!$^J4!%+[R!yJ+!#yN$Mj!#va$Mr!$^J0Mr!$^J3Mj!$^J/!$^<-!vV%!$^-%!s1%!$^-3Mq!$^-2!s\%EO4SMseQMs!$]x15qQ>6!y%$!5?e&!5@W0;Q!5?a$SMtQ;6QMY!$^&%7!{+~!{+T5!{+ASMu!5?7/5!{,+5!{,+5!{,/5!{,+!$`T+6!$`T%!$`L9!$`?j5oQ5p!s|+5oQ5q!s4+!$`I-!1cN>!$`>'6LQ!#C0|!50K8Q!$aA1WO9SMvQLp!$aA7!s@$O4SMw!$aA45q!$eC$QMt!$aA+MY!$aA%Mu!$aA4Mw!$aAG!#73$8!#73~!#73X6!#73O6!{++6!{++6!{+/6!#Mx/xQ>lQMvO1SMy!$d->MyO!$d-'Mz!#mp%!,uL':!$TFA7QMxQMv!$M?'!$RU,8!|W&7Q3!,W5-!#oV'xQ>v!to&{!$LG&M!s`$7Q>y!s@&|!$dNI!&5o~!&5oc!xRD!&4q&M}Q!ws0!wV5;!wVB8QM}!wV:9!wV&8!wV:}Q!wN-}!ss&!wF9QLdf!4za3!9%:~!9%:]!wCD!9$9&M~!wC=!9jh2!w:0:QM~!w:/4O!v{5~!v{/~!s\&|!$g98!vm%!7LB~!7LB]!vmD!7KD&N0QMy!$iO,MzQ!2zJ0!vb0;QN0!vb/BC!vb+!$iO&N0!vb-N0!s\%!vb2!$I#8!1%K\p+02=O;Q!0~t9!,{4,!5m7~!5m7]!wuD!5l6%QMy!$ja,!{a+?GQ!1%z2!w}0>!ut&!5uf~!5uf]!utE!5tq%N1!z;/CG!z;+!$&@&N1!z;/1!ur%!z;3!v[3L!$y;B!v[%@!v[~!v[Z>!v[G!//\&N2!v[/!${Q,!$o5&N2!v[/2!ur%!v[0QLS!$m0$!v[,WQ>|!v[>B!v[&!-Lb~!-Lb]!v[D!-Kp&N3!v[/L!1tl4N3!v[/3!ur%!v[1!$xp0!v6%!58_~!58_]!v6D!57j&N4!v6/!${-,!$qS&N4!v6/4!ur%!v6-Q!$xn$!v6'E!v6&!-@M~!-@M]!yFE!-?O$!yC0!$zN+!$nS&!uZ%!51>~!51>]!xjE!50@%N5!xI/5!w}%!xI/!y'&!$|#+=!$oM%!56{$O3SN6!$pa2!sS/!vK/!50`~!50`]!vKE!5/_%N7!$rw,N7!u|%!$rw:!'[1+!$rw&!5'5$O!$rw/N6QL[Q!$q~7!$|f,!$q~%J!sg+!$q~6!#KF,J!#KF%I!#KF0!$r=&I!ty'!$r==?\!$r=cK!$|%;sO!$r4YQQ!$qxbJ!$qx:?!%/1=!vr%!$qx'!w`/!vq&!wa'!tiY!sh$!w`$O;SN8Q1SQ!$q`4!%'|2SN9O2SN:!$qW&N8QN:!y~%!$qW$N9!$qW/K!$qW-]!$qW7@!'+}$!$pu5@Y!$pu~!$pu~!$puw7!zA_1!$nW>q3Hg!$py$q!+i-MBp!:TU$p+01XO6!%/TH1!3ZG%1!3Vv%3!:tjdm!:tjA21!$}jH!v%$r3C9!$@D$ri2s4C18!ul%si2t4C17!$hG$ti2u4C10!z=%u!s+%i2v5C594!s;%vi2w3_H!05t$wi2x2M!&z6$x!y97!y_/i2y3_H!s3%y!sSEz2_!:-r$z!sRE{2H!:l6${!{4?2!sR$|3KIL!s3$|i2}3Kh!9YU$}i2~3Kw!s3%~!tA+!&|R9i303KwrpB0130!sSE13Kin!sS$1!sSE23Khl!sS$2!sSE33Kp!sS%3!sSE43Kw!sS%4!vr?!vF$353P25!sS$5i363P24!s3$6!w$+!t5<73P23!sS$7!#3cBi383P2!zg$38!xVD393P2!z8$39!sSE:3P2!s3$3:!sSE;3P19!sS$;!sSE<3P18!sS$<!uWE=2P!uV%=!t#E>2P!s~%>!sR=i3?3HL'pB213?i3@5Vwr!:<U$3@i3A3Vti!s3$Ai3B6Vinlen!s6$Bi3C3Va!sC%Ci3D3Vn!s3%Di3E3Vhw!s3$Ei3F3Vih!s3$Fi3G3V!3_F$3Gi3H3Vsl!s3$Hi3I5Vlo!3]=$3Ii3J4V!3\z%3Ji3K7Vhshift!s7$Ki3L6Vhmas!sU%Li3M3Vh!sq%Mi3N3Vh!sa%Ni3O6Vw!sP+Oi3P3Vp!sP%Pi3Q4Vwsz!s4$Qi3R3Vw!sA%Ri3S3Vw!sk%S!#7ZE!4lX%;Q3;!4E',;!4gX$1<ef!;c;%@w!#7o_f!;c8'!,ln7!;c5Kei3T4Lil!}U$3Ti3U4Lai!s4%Ui3V4Ln!s4&Vi3W3L!vm&Wi3X3L!v5&Xi3Y3LIN!s3$Yi3Z5Lstrm!s5$Zi3[3LHD!s3$[i3\3LPV!s3$\i3]2LW!s2$]i3^2LS!s2$^i3_3Ls!z8%_i3`2HL!zz$`i3a2HK!s2$ai3b2HW!s2$bi3c3HRI!s3$ci3d1s!s1$d!uZ$Gi3e4reg!s:%eo").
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
  ltac2:(KReplay.run1z (kr_t_FillWin6uD ()) [] "#'7Cp%1p%2p%3p%4p%5p'2p'3g00b:S10g002iS11g000\S12g001_S13Q!s%1g002DS14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g01N<S1;p,5regs0g01O=S1<Q!t&%:S1=!sy$!sq&>O1S1?g00?SS1@!s=$g01O`S1Ag03`6S1BQ1?Q!sA&O2dO3S1CO2p,2raO3Q10Q1:Q!t=,Q1<!sV'!t3,DQ1AQ!so&D!sj&EO2g01P<S1Fp,2spO1!stD!tz$GO1S1H!sw-H!sw&IO2Q1Fp,1SO1O3g03mMS1Jp,2dsO1g00WJg00>GS1K!sv'!s%+=Q!w74!s;-=!s+'!uD&LO1!s$1S1MO1S1N!s<3O!t77=Q!sO5P!t`:=Q1MO!t;4Q!sT76!sJ1Rp,3memp,1S!v|$p,1pp,2zp!v-$p,3HFWO<g006XS1Sg0080S1T!vK,9JS1U!s5&!s,%3g03nXQ1KQ1OQ1PQ1QQ!t4METS1Vg01=OS1W!t4+3oaS1X!xv$<7Q!tM+Q!tH1f1O4g00@LS1Yg00BKS1ZQ!sl+O2g041?f6f5f4O3g01Q^S1[g0000!y5$:O2S1\Q1\Q1[Q1:g003LQ11Q12!vS&S1]O1S1^pB1000S1_Q1_g00@1S1`g01R8S1aQ1Kg01S;S1bp,2fx!z^09!wV1=!yf4!y`5!yc,c!wx'd!s/'eO!x`2O1S1f!{W'9Q1f!{W$Q1:e!wE%g01T<S1gO5Q!tm&f1!tg7!ta2!t68h!t6-h!t6+S1if0Q1gO5O3Q1`g005NS1j!xlB2ra!vF'p,3ROMf0!w{%;S1k!sm%:gS1l!sU'dsO2S1m!s@%<3S1n!t%-!xw&S1oQ1`!#3-'f1Q!~V&!y$-1S1pO3!xR$?O1S1qQ10g01VeS1rg01WES1sf0g042WS1t!z=$YcS1uO3S1v!t%,3f1O2S1w!#4=,!s8%xO3S1y!yE%i201rpB1120S1zO2!s$'i212m1pB0121O2i221R!s3$2O2!zF$!zO+_!s%$`Q!yz$Q!yu:fQ1AO3!w5%!wM$S1{!xZ5h!sL$S1|!wr/Q!w1$Q!vu$Q!v[5!#6]$H!s`&}O2Q!vZ%!uA-!u;'S1~!u9%!u7@!tf-!xp$!tZ1!tH4D!tH%20O2S21Q!#8Z,S22!sY$q!s\$rQ!wz&40S23O2Q!wu$24Q!wO'!wJ%!yR$1]=S25!#4X-f0!y`%!z^&g045<S26!yG'9!t7$S!#406Q!sL,3S27!sO$!zo%!s@-2S28!s@$J!s;-1S29!t]%`QS2:g01aX!|93dsO4S2;!xG%f0!vC&:g01bbS2<!up$^!sD+1g01c;S2=Q1]O1S2>O3O1S2?Q!sP'f2f1O1Q!s?%!z^'31x!v:$3!}:'O1!xJ,O2S2@!zp'42m'!xP$4!xc&2S2AO2S2Bf0!x\$~!x_A2Q!z9?!~'32O4S2C!y+02Q!z@-qQ!}C/4!}1$2DQ1xO3!x`/!zf3Q!t|%!tp94!tpP4O4S2E!tp04!tp=6!tp%F!tp>!tb85Q1|f1!tb/!#6VT!#=9%;!uC>5O4S2G!uC05!uC=7!uC%H!uC<!w,&!uC37Q1|f3!uCa4!uCE8O4S2I!uC08!uC=:!uC%J!uC=!twY5!twE9O4S2K!tw09!tw=;!tw%L!tw:!w:&!twU7!twE<O4S2M!tw0<!tw=>!tw%N!tw;!t6==O4S2O!t60=!t6=?!t6%P!t68!v,&!t69@O4S2Q!t60@!t6=B!t6%R!t69!t-7AO4S2S!t-0A!t-=C!t-%T!t-6!u<&!t-3CO4!t'0D!t'=F!t'%U!t'7!si/E!si=G!si%V!si4!tl&!sN+!si=J!si%W!si4g046Ug01mDS2XQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g01mc!#NH4!s$~!s$~!s$~!s$~!s$~!s$XS2YfIfE!#;w%fOf9f5fPf1fNg00RdS2Zg02<WS2[g02=7S2\O1g02=cQ!s0&>aQ2Zf1O2g02??Q2Z!s<$?]g02@AS2]!s8'@lS2^g02AKS2_Q2_g02AkS2`g02BKS2aQ!sQ&Q2^Q!sG$Q!sB%oS2bQ!tT$CZS2cQ2ZQ1Z!t<$f]S2dg02Ej!s;$4O2S2eO4g02G0S2fO7Q2=Q2_O1Q!t+9Q!t#'Dd!s-%FMS2gQ2ZQ!s+&!t;%@!#Wj&8!vP'hO2!sC-!#YU'2iO2O3!s@-4O1!s8%eO3Q2d!sZ1!s%%7!wN,jO2O4Q2fO7O8g02H7!u&,`!uf$HYf0f2g02IKS2kQ1rg02IeS2lO2S2mQ10!s9%JEf0f2O2Q2lO3dg02K1!vS%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#V\$8!so$YQ1Zf0O2Q1Yg00m[S2ng00BiS2oQ2oQ2hQ2iO2!ux,f1O2Q2jO2!#=@,8f0!#Y;+fNO2i297__arith!tG$9Q1YQ2nQ1X!#_e02_HQ2YO1O2eO<!#X+EfKQ1ifGQ!#]HA=!s%1!#^}-dO1S2p!|L;q!#]Z+2q!#]Z+2r!#Oa0!#]UUg047nQ2Y!sH$!#V,+O3S2sO;S2t!t#$!#Uv&sO2S2u!s9$!#VZ9sO3S2v!sH$JQ2sO1S2w!s4$o!#XF39LS2xO!#XF&y!#BW&wQ1;fMf!{;$!x:-3!#Q'+!#Rw%!#U&'O!#\oFfLQ1|fH!wi9!w#$O3S2z!vo&S2{!vr%!uw%!uj%!uN%!uF/!u+2N!#D`$|!u/KQ!#W-'!u+<NQ1|fJ!u+%!tbXP!tb%}!tbE!tT>OQ1|fK!vZ12Q!vL+!teA2C!te02DQ1;fQ!te%~!teC!#XK5!tN&QQ1|fM!tb14!tbLE!tb1FQ1;fS!tb$30!tb=!tT5RQ1|fN!tT15Q2z!#XNcQ2!#R=%!u36G!u31HQ1;fT!u3%1!u3;!#X,/!tw&TQ1|fP!u317Q2z!#X>c!u3?I!u31JQ1;fW!u3%!~P<!tVZ5!tV?K!tV1LQ1;fX!tV%3!tV9!#WT\!tV?M!tV1NQ1;f[!tV%4!tV:!so9O!so1PQ1;f\!so%5!so7!uE%!so6Q!so1RQ1;f_!so%6!so8!sg3S!sg1TQ1;f`!sg%7!sg5!tV&!#4w-!#V:2DO4!sy1UQ1;fc!sy%8!sy6!sq=E!sq3VQ1;fd!sq%9!sq3!tj&!sq9H!sq3WQ1;fg!sq%:!sq4!si7I!si21;fK!sf%;Q1;fh!s2%<!sr1!#YW9K!t]3|Q1;fk!si%=!si1g04:ffMfIQ2sfAf9f=f1O7!#<5FOQ2r!#8Y2!#wB=!#y--=Q!#@p;3>!#@p+3>!#@p+3?!#@pe1UG!#?q$3@O;S3A!sp$!w5'1Q1EO2Q1FQ2n!sy$!u<4LO1S3BO1S3C!t~&2O1S3D!#[x%!#@a,1XLS3E!#@a&3F!t4'wQ!#;/1!#b4%!#@UVPQ2zfL!wF9!vd$O3S3G!#@U&3H!vW%!uk/21Q3DO3S3IQ1qQ!tt/1;fR!yE%J!t}E!#@KERQ2z!#;c&!tX1!tJ5!#:X1!tA2!t3>SQ2zfO!#@&2!uy+!uv51;f2Q20O2Q!x2'!tV+!#@&$Uf!#ES2!t\0!#?y<UQ2zfQ!#?y2!tYA4!tY$S3K!t\6FQ3!tV8!tH5VQ2zfR!#?m23G!#?md3@!#k+%!u#'5!u#&L!u#6HQ!#<&1!#iM-!u#0XQ2zfT!#?a23G!#?ad!u#48!x[;JQ!#<P1!#j;+!#?RV!tG49!tG;LQ!#=$10!#?C_!tG4<!tG;NQ!#=X1!#jp2=!s`;PQ!#=Q1!#jg2?!s`;RQ!#=810g04<?fAf=Q3@f5f1O5!#5O,!{@3BQ3?f>!y?10!$&f$>!yA/!tV'0!#7v&!v]$!$<1$!sE1!$=A-!s@1!$<H'6O1S3M!$<@+3M!$<@$3NO2!$<z-3NO2!sm>=Q15O1S3OO1S3P!su-P!su&Q!su2Q!su@3Q3O!#;t$R!sr-R!sr&S!sr2S!tiB!sr'T!sr-T!sr&U!sr2U!tfB1G!sr%V!sr-V!sr&W!sr2W!vQC!sr&X!sr-X!sr&Y!sr2Y!tfC=!$AY$3Z!sz%[!sz-[!sz&\!sz2\!vVC!sr&]!sr-]!sr&^!sr2^!sr?3CO1S3_!sm-_!sm&`!sm2`!taCB!ta%a!sr-a!sr&b!sr2b!sr%!#Z&1=WS3cO!#@G&d!t7,2!#>N$eQ1;fD!#;^:!s$7!#@b5!~93CQ3Gf?!~98?!~99!#4^$!$5h,3f!v5<4O1!#AD%g!~O+S3h!sV8!~J$O3S3i!vL2iO2S3jO3S3k!s_9P!s_&l!s_2lO2S3mO3S3n!s_9R!s_&o!s_2oO2S3pO3S3q!s_9T!s_&r!s_2rO2S3sO3S3t!s_9V!s_&u!s_2uO2S3vO3S3w!s_9X!s_&x!s_2xO2S3yO3S3z!s_9[!s_&{!s_2{O2S3|O3S3}!s_9]!s_&~!s_2~O2S40O3S41!s_9_!s_%42!s_142O2S43O3S44!s_9a!s_&5!s_25O2S46O3S47Q1qQ!|%+!{x%E!{xU!#G]+!{u3EQ3GfA!{u8A!#Dn-!{Y$!{/%!zT%!yy%!yF%!xk%!x8%!w]%!w&%!vO%!ut%!uA52V!u;K!u,5FQ3GfB!u,1!$@w%B!u,-2!#?O01Q!}M-!s@3iO2Q3j!s>5lO2Q3m!s>5oO2Q3p!s>5rO2Q3s!s>5uO2Q3v!s>5xO2Q3y!s>5{O2Q3|!s>5~O2Q40!s>4!z<$43!s>55O2Q46!#6}$!#6c+wQ1;fH!y`M!#Gu6HQ3GfD!wK13!wK%D!#6I33K!#AU;4!w]<4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:4!w]:2FQ3;!wWJ!vx,L!vx<5!vx<5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx:5!vx;HQ1;fL!{WK!#K-17!#>C3!tC08!w,<8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,:8!w,;JQ1;fOf1O2S48!w0H!s}/9!vg<9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg:9!vg;LQ!#v=1!v^8!zf2;!v^<<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^:<!v^;NQ!#vR1!v^9!sr/=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB:=!vB;P!#d/9O!yx=?!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB:@!vB;R!#d=9!y\<A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$:A!v$;T!#e>7!yB>C!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$:D!v$;U!#fB7!y$<E!uf:E!uf:E!uf:E!uf:E!uf:E!uf:E!uf:E!uf;V!#ga5!xf>G!uf:H!uf:H!uf:H!uf:H!uf:H!uf:H!uf:H!uf;W!#i$5!xL<I!uL:I!uL:I!uL:I!uL:I!uL:I!uL:I!uL:3;!#jl3!x2>K!uL:L!uL:L!uL:L!uL:L!uL:L!uL:L!wr;|!#lX3!wp<M!u2:M!u2:M!u2:M!u2:M!u2:M!u2:48Q!$+'10!wV<O!u2:P!u2:P!u2:P!u2:P!u2:P!yd;JQ!$,D10!w<:Q!tp:Q!tp:Q!tp:Q!tp:Q!tp;0Q!$-B10!vz:S!tp:T!tp:T!tp:T!tp:T!tp:1;fVf1O2Q!$/O10!vf8U!t\:U!t\:U!t\:U!vN;2Q1;fl!#S$:!vR2W!t\:X!t\:X!t\:X!v:=Z!v:$1;fo!#P]$!|98!ss0Y!tK:Y!tK:Y!v%;4Q1;fp!v%9!v#2[!tB:\!tB:\!ug=^!ug's!ug%!|n6!sq0]!t1:]!uM;6Q1;ft!uM7!uK2_!t$:`!u3=b!u3'w!u3%!#]]3!so0a!tq;8Q1;fx!tq5!to2c!tW=f!tW'{!tW%!~b2g03cnS4=Q1\Q2AfeQ4=!$1[3!$vG+f!#cU$!%%s7f!#[[8qQ24!uD'<!$l85!$}~%!$1M$fvg036CS4>!tJ5e!tJ%v!tJ$S4?!tM2e!#tG44@!tP4:!tP4S4AQ1`Q!%&x1v!$+'$!$'~%Q!%&s1!%&P$!%&<$2!s8%:Q!%%g'!#:2&:Q!%%;-x!%%;3!tN$!%%6&v!%%6$S4B!#5D&S4CO2S4DO2g03dHS4E!v/1p+029Q1|p+025!v3&FQ4?p+021Q!sT%4F!sT-1\Q2zp+01X!sT&G!sT%1T!sT'G!w3+zQ3G!w1&Q4?frfaO6O6O6Q4>Q4@Q4Df]!s1$AQ4C!w$'sf1Q!#z_$rQ2kQ1r!$[A$!#{%&2!sC$!%+}$r!s=,4!s=-!x:'kf5O2S4H!#rd,f5O2O3i2:1E!vV$:f1!sj,3!sj$S4IQ2lO3g04?0!s~$f0!s4$@OS4JQ1q!t:%!s8$fS4K!sf$qQ3gf5O3Q!sH%5g02O`S4L!uK$0Q!s/%3i!s/'l!s/'o!s/'r!s/'u!s/'x!s/'{!s/'~!s/&42!s/'5Q2[Q1qO1S4MO3S4NO3S4OO3S4PO3S4QO3S4RO3S4SO3S4TO3S4UO3S4VO3S4WO3S4X!vO/lf6O!#v2-f6O2S4YO3!#3'%!u\$6O3g01oQS4Z!s8%!|%049!|%$i2;2H!%8I$;!}J$0!w,+Q3gQ!%4S'g023PS4[Q1:!}N$!tW$0Q1:f0!#x|/gO2S4\O3i2<1b!sw$<g04A@S4]!tD$\!sd$p+02LO4Q1;fn!sZ$fbO6!sT$;f7f0f6O7i2=1H!s9$=f0O1!wv&6Q!v#$!x;+20f7!x;+7Q4W!vD/nf8!vD18O2!vA-20f8O3Q!v<%20!v<01;fq!#6G$!#3E$!v<620!v<,Q!v7$!#4;+!v<:20O2S4^O3!v7%Q!v2&^!s_,p+02M!v7%p!sU$fh!v7+9f0f8O7!v248!um%!{G,if9!v2+9Q4V!v2/pf:!v21:!v203if:!v2+3i!yH1:!v+>3i!v+,f!xg%;f;f0f:!u$6:!tc%!u$,lf;!u$+;Q4U!u$/rf<!u$1<!u$1lf<!u$,l!x43u!x4B3l!u--`!u-&=f0f<!u-6<!ti%!u-,of=!u-+=Q4T!u-/tf>!u-1>!u-1of>!u-,o!w01;!u$?o!u$-^!u$&?f0f>!u$6>!tc%!u$,rf?!u$+?Q4S!u$/vf@!u$1@!u$1rf@!u$,r!w03y!w0Cr!u--\!u-&Af0f@!u-6@!ti%!u-,ufA!u-+AQ4R!u-/xfB!u-1B!u-1ufB!u-,u!w01<!u$?u!u$-Z!u$&Cf0fB!u$6B!tc%!u$,xfC!u$+CQ4Q!u$/zfD!u$1D!u$1xfD!u$,x!w03}!w0Cx!u--X!u-&Ef0fD!u-6D!ti%!u-,{fE!u-+EQ4P!u-/|fF!u-1F!u-1{fF!u-,{!u-2p+01@!u1C{!u1-V!u1&Gf0fF!u16F!tl%!u1,~fG!u1+GQ4O!u1/~fH!u11H!u11~fH!u1,~!u16B!u1C~!u1-T!u1&If0fH!u16H!tl%!u1+42fI!u1+IQ4N!u1-p+01AfJ!u41J!u4042fJ!u4+42!u46D!u4B42!u4-!%OK$;fKf0fJ!u46J!to%!u4,5fK!u4+KQ4M!u42CfL!u41L!u415fL!u4,5!u46F!u4C5!u4-P!u4&Mf0fL!u46L!to$g031X!t30Ef!$JH0fN!tt%n010!s#%!sq,n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sFF212:!sL$!#B>$rQ4I!#Eu%4A\f4Q23Q3cf3f0O5!y4+f4g02O!#K}$3Q3cO3S4_O!#C?0!|s&5O2S4`!s8$0!#CD$4Y!#C4&S4a!sT0b!sT%bQ!s>12?f5O2Q4ap+01ff5g03eOS4cf5Q1tQ4_Q2mf0O!sI$b!z4%5Q!sD$2x!sD/O6Q4`fo!sC'3E!sC3Hf6f5f1O2O6i2>4Hbig!v=$>!v=%n0112<00020101f0O1!v['212<!sJ$!|T+!#RlB3@O!%UZ%^BS4d!$i5&!$W|+fvO4!sG%_MS4efv!$en+RO2S4fQ1R!#S'$4e!t'%g00CFS4g!s<,g00F0S4hp,1pO1g00G8S4iQ1D!%$o,2S4j!sX0H\S4k!sX%Q!sA2JiS4l!sA'!sn%U!sn-m!sS0M8S4n!tH+N>S4oO3Q!#TJ+!#_S+!vH2w!#V6]wO!#V66y!#V6@w!%XF0fn!t`3x!x&8Q!w}8y!%Hm$4efyQ!wk1yp,1SQ!wf-yQ!wa'!w//yQ!wE7yQ!w@,m!s</!w%&Q!v|$!v+2y!v+8{!v+Ay!v+1!wm,!ue8z!ue+z!ue2z!ue3z!ue8z!ue8z!ue8z!ueAz!ue8|!ueAz!ue5Q!zR5{!zR^{!te8}!teA{!zR20!wE9|!wE+}!wE2}!wE3}!wE8}!wE8}!wE8}!wEA}!u^7!#Ew&!ua>}!wH94ef~!uJ2~!uJ3~!uJ8~!uJ8~!uJ8~!uJA~!uJ;A!uJA~!uJ3Q!yj4!v8$!ym]!se$!tl;B!tl@!sa%!yv4e!uN$!w91!ss$!w<2!s:$!w?7!s?&k!s?;!wE5!s?&!wH>!sH$!u];D!u]DB!wN7!tF%C!uM6C!uM;C!uM;C!uM;C!uMDC!uM;E!uMDC!uM1Q!ys8D!ysaD!tm;F!tmDD!ys:E!w96F!w9;F!w9;F!w9;F!w9DF!uJ;H!uJDF!w95!tD%G!u7;G!u7;G!u7;G!u7DG!u7;I!u7DG!u7/Q!yH8H!yHaH!tk;J!tkDH!yH:I!v{;J!v{;J!v{;J!v{DJ!u6;L!u6DJ!v{3!tB%K!tt;K!tt;K!ttDK!tt;M!ttDK!tt,!xo9L!xoaL!ti;N!tiDL!xo:M!v`;N!v`;N!v`DN!tu;P!tuDN!v`1!t@%O!tY;O!tYDO!tY;Q!tYDO!tY'!x99P!x9aP!tg;R!tgDP!x9:Q!vE;R!vEDR!t\;T!t\DR!vE/!t>%S!t>DS!t>;U!t>DS!t>%!w[9T!w[aT!te;V!teDT!w[:U!v&DV!tC;X!tCDV!v&-!s{1W!s{;Y!s{DWO1!v};X!v}aX!tc;Z!tcDX!v}4!t&2Y!t&;\!t&DZ!ug'!sc5]!scD[O1!vJ9\!vJa\!uF;^!taD\!vJ4!sl5_!slD^O1Q4>!uO6_p!#ZK3S4p!t{$!%_R83@O3S4!%#L$!%`/%3@O2S4r!s9$JQ3@O1S4s!u|6_O3S4t!v#9a!u9:S4u!u<,_O1O2S4vO2S4wO2S4xO2S4yO2S4zfUQ4>Q4qQ4yg04C=Q2sp+020O2!s>$rQ4xg023nS4{g01G<S4|!%Hm$4}g00f[!s3&~O2S5!#f5$!uG%0Q2Zg00QRS51!s1%cjS52!sU%53O2S54Q4jO3S55!sW+Q!sR'iPS56!sR$O2!%cn/57!sS410dS58!sS+U!sS-!yj$10g01ZCS5:g00SBS5;g00T[S5<!sZ%1Q5;Q5<!s]'1S5=O3S5>!u=-1LdS5?!sU$Q5?!t/-@!t\,1T!sF%!t|0A!sC'U!sC&!tl/BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5H!u_2Q52Q1rg003nS5If1Q1rQ5IQ4{Q4}Q2og01:[S5!%fE%5KQ1W!v1&S5LO2S5Mg024KS5Ng025jS5OQ2sg027ES5P!t,$3Q5Lg028XS5QQ1rQ2ZQ4{g04DaS5RQ2nQ4~Q!sq%SO2Q5RQ5S!#po'20001S5TO1S5UQ1ZO5S5VO2Q2oQ5LQ5TO2O2S5W!u&2!sB$RO2S5XO2S5YQ5NQ!tf$Q!ta+4}Q!t\-!tT&4}O2S5ZQ2nQ5X!s4&[O2Q5ZQ5[!tb-101S5\O1S5]!tb&^O2S5_Q2oQ4|Q5_O1Q5\!tj%`Q2s!sa3a!s73b!sK6c!z5$!#De&!ww06Q!sD&!y&-!sK48!sK+U!sK35:!zY%!sH%1Q5=!sf0?!s>$!zO/!zL0!sC$!tH0!zI'!s@%!t=,!#6#-i2?3HK2pB112?f0Q5M!~3&!zO:Q!zJ$5WQ!vL5d!v8@d!v8Gd!v8Dd!v8:d!v8?d!v8<d!v8=!v1+4[!t3$4!s+$!v4,f!#J[%5G!sR'i2@1zpB012@S5eQ5Hg04F:S5fQ55Q5GQ5H!s/'fQ57Q5F!s8$!s/%fQ59Q5E!s8$!s/%fQ5>Q5D!s8$!s/%fQ5@Q5C!s8$!s/%fQ5AQ5B!s8$AQ5Bg04FWQ1VQ1Zg00PMp,2zp!~s%g!w31=O2Q1ZO3S5h!sd$gQ4>!tl%f<!s1$7Q5Ff:!s1$9Q5Ef8!s1$>Q5Df6!s1$@Q5Cf4!s1$AQ5Bf2f1O4!s$,S5ii2A2H!#}m$AQ5hQ5i!s2%p,4HINPO6i2B2H8!s;$Bi2C2H!$;H$Cf0O5!sQ%i2D2H!s2%D!s<+Ci2E2H4!s2$E!s<+Di2F2H!#z9$F!s<+Ei2G2H!#xh$G!s<+F!s+$=!s6+?S5j!v8'VO2g04G3S5k!s6$3Q5LQ!#5<%O6!{~95W!{b@W!{bGW!{bDW!{b:W!{b?W!{b<W!{bCeQ5Y!~lH!#6K6l!v0@l!v0Gl!v0Dl!v0:l!v0?l!v0<l!~lO5eQ!yK,^O2Q!yF+4}Q!#9x%!yF<`!v<@`!v<G`!v<D`!v<:`!v<?`!v<<`!yFFj!$$]%1!xu%!$$S$!s:7!sQ:!z#>Q50Q!#=$7m!vj@m!vjGm!vjDm!vj:m!vj?m!vj<m!vjE2uQ4!$Nn$?ep+024!#Kb$4sQ4wg04H!#D%$!t?+g04InS5n!#Jw$5oQ5n!#DJ%pO3S5q!u&'!#K@%5rQ5KO3S5s!#Om$5qQ5s!ss$YQ2nQ5rg00@hQ1D!%T[,=Q1!&>9+2S5tO2S5uQ5oO2Q1VQ5oQ5tO!#N;$!su%!|:&p!ul$!t%$5u!$V:$Vf0!sS&!#;v$!sQ'K!sQ,2n!sJ&Q5p!t/&p!sZ0!$X^$5rf0O6Q5of1O6i2H2E!sE%Hi2I2E!&3{$If1f0O2n21!$3r$1012!yZ&i2J1a!z:$JQ4se!w$$tQ4vf5!s1$!#Ml0!sm$!#;&,Q1`Q4pQ4zO2eQ!#Ro7_!#RoN4w!xr'ei2K5Hrom!#:W$Ki2L4Hgr!s4%L!uD+0!uD3!#:u$i2M4Hag!sT%M!sT'01!sT;N3_!#<R%N!sSEO3_!#<i%O!sSEP3_!#<j%P!sSEQ3_H!x&%Q!sSER3_H!xK%R!sSES3_!#>W%S!sSET2_!$W5$T!sREU3Hz!uV%U!yy=!yF,i2V4Hfr!v]%Vi2W3C2!w?%W!xBEX3C2!s`%X!t:=!sS'Y3C2!tg%Y!sSEZ3C2!w?%Z!sSE[3C2!w?%[!sSE\3C2!s3%\!sSE]3C19!s3$]!sSE^3C1!#Dh$^!sSE_2C!t#%_!xAE`2C!s~%`!sREa2C!v%%a!sREb2C!w&%b!sREc4Hms!xZ%c!uTEd2R!sR%d!t$7123000i2e1epB212ei2f4Hf!#3R%fi2g2B!tg%g!se+!zB<h4HRI!s`%h!tgEi4Hms!sT%i!sTEj2!#5D%j!u==!sR'k2R!sR%k!sR?!ud%l4Hfr!uX%li2m3HL!s3%m!ueEn3H!v:&n!u6+!sS<o3HW!sS%o!ucC!s+$?!v1Ep4HRI!sz%p!sTEq4Hms!sT%q!sTEr2m!sR%r!w5Es2R!sR%s!w5Et4Hfr!{|%ti2u3A1!sm%u!w5Ev3HL!s`%v!t67!sS1w3HK!sS%w!sSEx4HRI!sT%x!sTEy4Hms!sT%y!x9H1!vaEz2R!sx%z!vaE{5Vlook!s5${i2|5H!s5+|i2}2HW!s2$}i2~3HBS!s}$~i303H!w2%30i312!#<:$31i322!#;q$32o").
Qed.

End Walk.
End FXG.
