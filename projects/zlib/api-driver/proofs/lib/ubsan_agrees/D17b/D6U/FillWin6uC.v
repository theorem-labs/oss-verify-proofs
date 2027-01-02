                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uC () := KReplay.lz_vm "#$cFC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6U:FillWin6uA2RI!sqk4CSTL!ssk5LREGS!w/25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!yf>Z01C!wbs;cs_avail_in!t't7ds_strm!uf>t!sB<3pow!v'@2!t~t<ds_lookahead!x-82eq00C8!tFVPropExec4getrK!}^D!~s-!tM-4True01C!se@4BvWfC9!trU2E1:SymEx2Expr2zw!sk[!{q&Mem5fp_sp!|g`6Segs6u8s6u_segs!tce4fp_S!z6=add!t2Z8DSLayout8dsl_SIZE!t{iW!t^dp_window!ul=mul!|^t9ds_w_size!y`iPV!v#c6p_prev!t]iHD!t]fhead!#4wwhash!wBj7fp!#7n$!uee!sm_Z!{4'z!|ll5fp_IN!t_c5zp!#<,i6ZIface7arr_lenI!#;F>0!yMt8cs_input!t$h!w+'!uN$wf_wsr!wwiwf!tnxhsr!s~t5wf_ni!wot:cs_next!#C;j!u%3ai!s}t8wf_inlen!#9y<sub!#Cw?3!#Bq9x00I!#BqU6CatSim6msteps!#C]bmkst!#@vf7s6u_rom!#Nf;4bool00C!sF<andb!w'=ltb!zMt=MIN_LOOKAHEAD!th=neg!th>eqb!~~Z9!#F4$Tac6reg_inK!tQ<list!#SS-!sF81K!wCA2!#A`x!#C$$!#NCvprev!t#x!#@Lj!#;>%3arr!tvxwrapC!#3D67f_equal!u;n4p!u<Z!#VJ7ub_S8!|C<6modulo!t<p1!stk8ub_strm!swt8!swk6ub_hd2!suopv!supinp!#Akd3z!#::a!tc-3FRM!t`Z6MemRel6mapped!ska9!s7$_ou!uOl2LF!#3$73not!#8^;!#dc&2!#TPcdsl!#M3$!tR75proj1!t2c;!t2$calars!srh!#:P$A!src9dsl_prev!spiheadA!#O9b;z!vJe!sr'9zsl!#Mn%!{Z`4cell!zI<3na!#@h>!sE$1!yt86eq_ind!#9[;7add_0_r!u~c<zsl!#h;+!{N<2!#5GdAszwrap32_u64_zero!#JY7!#d}$0I4!uo&9micromega:ZM!s1';!v+%!tV$!#pM=!#Dh$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#JB=!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#mU72eq!#LJC1!t:A=!t:0C!{6<4find!#<>8if!#n\e6!~@%!#4b;8ltb_spec!{M<8BoolSpec!#w6=8eq!slB7reflec!|>$!sI'5Lists7ListDef6Forall02I!#8KY!uk%8sidecond00C!sobc_denot!#Ssc3mkE!#UC;3app!t0d6NoVal!#rQe3fam!ufeF0'K!x3j1K!$,:?5Instr;branch_!sX$5K!|Cd4e!#5z$!soj2!v'k5!v'T!v]U2!ulk;!sok<!#>j?3!sD@!#<lF9!#:@H!sqG3!#7Wd2e!#8]88!#ES$_r!#eU_3rdn!#NcC1!$7>:?!s<26BvBase=bytes_le_to_Z!#I2`<cell_read_a!$-r<6of_n!sF>9mod_small!#?=D3!xFF7!#G=75False!#D07!#G>:2!z&D5Psatz06!sOK4!uX>3Pol!#B_E!sp&2!u>N1!#=\B1!#<k`9scs!#<li=!t`%_of_rev!#Cv73and!#8=l3!u%d7pins_ok!#KA<prod00I!u$j0K!t7A!#JoE4!y|K5!sOK7!tCE5!#6mevv!wud8vb_goals!wv<3nat!$#nh;Lmatch!#xy%b_range!t#s2wb!tztp!tz{pb!xte3vf1!xuef!xu&!~^erg!sp$!#Lx`6region00K!smh!#7xa7flat_ok!#Lw<snd!t1a6sok!t0@fs!#9Ed8!wb&!xTe;symex!#W,$!#n4kfwC!tgd4RVal!yKa9sym!$Q=%1!{+bsentry!#;3[!t_5!#Una3run!xje!uK$!t_%!zn<6length!$:;=N00!$Kj@;bv_unsigned!sPA5bv_eq!~Bbregs_ok!}}c_r!$KF\!#6D,chang!#v?[!so-sr_pins!uMa5sr_i!#58binv!v~d4s_pc!sia9mem!#Hm_!v2+_log!#eZ9x0!$%Gk9LREGS_via!x{d:!$5P$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof using . intros P H; exact H. Qed.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap1 : ds_wrap ds = 1.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lc_small : forall regs m s len,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw len -> 0 <= len <= 65536 ->
  ds_lookahead s + len + ds_insert s < 3 ->
  let s' := set_lookahead s (ds_lookahead s + len) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x348)) : word) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s + len)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s len HRI HW HK HL H10 Hlen Hsm s'. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _). cellS Hz dsl_insert C5932. cellS Hz dsl_lookahead C180. trim.
  run_open 15%nat [true] [RVal (EVar 42); RVal (EVar 43)] [(10, EVar 41)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65537)]
      [len; ds_lookahead s; ds_insert s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  eexists R, _. split; [rewrite ?(szwrap32_small (ds_lookahead s + len)) in Hms by lia; exact Hms|].
  split; [apply RI_lookahead; [exact HRI | exact HK]|].
  split; [apply CSTL_lookahead; exact HK|].
  split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. rewrite ?szwrap32_small in A10 by lia.
  split; [rewrite A10; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Definition ILREGS (regs : bvmap 5 word) (s : deflate_state) (str : Z) : Prop :=
  getr regs 11 = zw (ds_insert s) /\ getr regs 10 = zw (ds_lookahead s) /\ getr regs 13 = zw str
  /\ getr regs 14 = zw (ds_hash_shift s) /\ getr regs 12 = zw W /\ getr regs 16 = zw (ds_hash_mask s)
  /\ getr regs 17 = zw (ds_ins_h s) /\ getr regs 15 = zw (18446744073709551615 - W).

Lemma lc_big : forall regs m s len,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw len -> 0 <= len ->
  ds_strstart s + ds_lookahead s + len <= 2 * ws ->
  3 <= ds_lookahead s + len + ds_insert s ->
  let str := ds_strstart s - ds_insert s in
  let s1 := set_lookahead s (ds_lookahead s + len) in
  let s2 := set_ins_h s1 (arr_get (ds_window s) str) in
  let s3 := set_ins_h s2 (update_hash s2 (ds_ins_h s2) (arr_get (ds_window s) (str + 1))) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x294)) : word) m' s6u_rom)
    /\ RI m' s3 /\ CSTL s3 /\ LREGS R /\ ILREGS R s3 str
    /\ (forall r : reg, reg_in r [5; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s len HRI HW HK HL H10 Hlen Hsl Hbig str s1 s2 s3. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_insert C5932. cellS Hz dsl_strstart C172. cellS Hz dsl_window C96. cellS Hz dsl_hash_shift C144.
  cellS Hz dsl_hash_mask C140. cellS Hz dsl_lookahead C180.
  pose proof Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  assert (Hcw : cells s6u_segs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply (wf_wb _ _ _ HW). rewrite <- Kwl. exact Hj. }
  clear Hwin. pose proof (fun j (_ : 0 <= j < 2 * ws) => wb_range (ds_window s) j) as Hwr.
  replace (ds_strstart s) with (ds_insert s + str) in C172 by lia.
  apart 1%nat 2%nat. trim.
  run_open 45%nat [false; false; false; false; false; false]
      [RVal (EVar 42); RVal (EVar 43); RVal (EAdd (EVar 43) (EVar 44)); RVal (EVar 34);
       RVal (EApp1 0%nat (EVar 44)); RVal (EVar 45); RVal (EApp1 0%nat (EAdd (EVar 44) (ELit 1))); RVal (EVar 46)]
      [(10, EVar 41)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65537); (44%nat, 65537); (45%nat, 32); (46%nat, 65536)]
      [len; ds_lookahead s; ds_insert s; str; ds_hash_shift s; ds_hash_mask s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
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
  symex_reg HR (11%bv : reg) as A11. symex_reg HR (10%bv : reg) as A10. symex_reg HR (13%bv : reg) as A13.
  symex_reg HR (14%bv : reg) as A14. symex_reg HR (12%bv : reg) as A12. symex_reg HR (16%bv : reg) as A16.
  symex_reg HR (17%bv : reg) as A17. symex_reg HR (15%bv : reg) as A15.
  split.
  { unfold ILREGS. subst s3 s2 s1. dsred.
    split; [exact A11|]. split; [rewrite A10; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A13; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [exact A14|]. split; [exact A12|]. split; [rewrite A16; rewrite ?szwrap32_small by lia; reflexivity|].
    split.
    { rewrite A17. cbn [fam].
      rewrite !(wb_get (ds_window s) ltac:(intros j Hj; apply (wf_wb _ _ _ HW); rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia).
      replace (ds_insert s + str - ds_insert s) with str by lia.
      rewrite (update_hash_sllw (set_ins_h (set_lookahead s (ds_lookahead s + len)) (arr_get (ds_window s) str))
                 (arr_get (ds_window s) str) (ds_hash_shift s) (arr_get (ds_window s) (str + 1)) (ds_hash_mask s))
        by (dsred; try reflexivity; lia).
      reflexivity. }
    rewrite A15. apply zw_eqm. rewrite lxor_m1_mod64 by lia. rewrite Z.mod_small by lia. reflexivity. }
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

Definition il_clob : list reg := [5; 6; 7; 11; 13; 17; 28; 29]%bv.

Lemma il_exit : forall regs m s str,
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  ds_insert s = 0 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x294)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x348)) : word) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s str HRI HK HL HIL HIV Hz0. open_fw. open_lregs HL.
  destruct HIL as (I11 & I10 & I13 & I14 & I12 & I16 & I17 & I15).
  destruct HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb).
  rewrite Hz0 in I11. trim.
  run_open 10%nat [true] NoReads [(11, ELit 0); (10, EVar 41)] [(41%nat, 65537)]
      [ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. split; [exact A10|]. fr_weak Hfr.
Qed.

(*      (      , G02 for              ): il_fin as five sentences il_fin_a. il_fin_a2. il_fin_b. il_fin_b2. il_fin_c.
   (                            ,              ,                 ): the same tactics on the same goals in the same order, cut
   after the Hp2 replace and at the HRI2 / Hh2 / HRI3 asserts (each assert's second branch moves to the next piece). Each piece
   but the last ends with a marker l1_fin_mark (Xb, Yb, m, s, regs, str) of il_fin_a's match values; the next piece matches the
   same hypotheses through it (HK pinned to s), binds the earlier pieces' facts it names by pattern, then clears it. *)
Local Definition l1_fin_mark {A : Type} (a : A) : Prop := True.
Local Ltac il_fin_a :=
  lazymatch goal with
  | X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL _, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I13 : getr _ 13 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    eexists R, _; split; [exact Hms|];
    repeat match goal with H : hidden _ |- _ => unfold hidden in H end;
    fold X; fold Y;
    (* [comment removed for export] *)
    rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    rewrite (szwrap32_small (ds_insert s + -1)) by lia;
    (* [comment removed for export] *)
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (RI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    pose proof (CSTL_ins_h s X HK) as HK1; fold s1 in HK1;
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells s6u_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell s6u_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    assert (L1SD : l1_fin_mark (Xb, Yb, m, s, regs, str)) by exact I
  end end.
Local Ltac il_fin_a2 :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?Xb, ?Yb, ?m, ?s, ?regs, ?str), X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL ?s, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I13 : getr _ 13 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI1 : RI _ s1, HK1 : CSTL s1, Hp2 : cells _ (wbytes (wbytes m _ _) _ _) PV 2 2 _ _ |- _ =>
    clear L1SD;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : RI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (RI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      (*      (      , G02 for              ): the SC/CSTL side proofs try tauto on HK alone first (clear - HK), then the original full-context tauto *)
      | rewrite arr_len_set; subst s1; dsred; unfold FillWin6uA.CSTL in HK; first [ (clear - HK; tauto) | tauto ]
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb;
        match goal with K : arr_len (ds_prev s) = _ |- _ => rewrite K end;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (L1SD : l1_fin_mark (Xb, Yb, m, s, regs, str)) by exact I ]
  end end.
Local Ltac il_fin_b :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?Xb, ?Yb, ?m, ?s, ?regs, ?str), X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL ?s, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I13 : getr _ 13 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI2 : RI _ s2, HK1 : CSTL s1 |- _ =>
    let HK2 := fresh "HK2" in clear L1SD;
    assert (HK2 : CSTL s2) by (apply CSTL_set_prev; [exact HK1 | rewrite arr_len_set; subst s1; dsred; unfold FillWin6uA.CSTL in HK; first [ (clear - HK; tauto) | tauto ]]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells s6u_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                      HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
        apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
        match goal with Hh : cells _ m HD 2 2 _ (arr_get _) |- _ => exact Hh end
      | assert (L1SD : l1_fin_mark (Xb, Yb, m, s, regs, str)) by exact I ]
  end end.
Local Ltac il_fin_b2 :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?Xb, ?Yb, ?m, ?s, ?regs, ?str), X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL ?s, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I13 : getr _ 13 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI2 : RI _ s2, HK1 : CSTL s1, Hh2 : cells _ (wbytes (wbytes m _ _) _ _) HD 2 2 _ _, HK2 : CSTL s2 |- _ =>
    clear L1SD;
    let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell s6u_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : RI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                             (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (RI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6uA.CSTL in HK; first [ (clear - HK; tauto) | tauto ]
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb;
            match goal with K : arr_len (ds_head s) = _ |- _ => rewrite K end;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (L1SD : l1_fin_mark (Xb, Yb, m, s, regs, str)) by exact I ]
  end end.
Local Ltac il_fin_c :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?Xb, ?Yb, ?m, ?s, ?regs, ?str), X := ?Xb : Z, Y := ?Yb : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : RI ?m ?s, HK : CSTL ?s, HL : LREGS ?regs, Hprev : cells _ _ PV 2 2 _ _, Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536,
    I13 : getr _ 13 = zw ?str
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI2 : RI _ s2, HK1 : CSTL s1, HRI3 : RI _ s3, HK2 : CSTL s2 |- _ =>
    let HK3 := fresh "HK3" in clear L1SD;
    assert (HK3 : CSTL s3) by (apply CSTL_set_head; [exact HK2 | rewrite arr_len_set; subst s2 s1; dsred; unfold FillWin6uA.CSTL in HK; first [ (clear - HK; tauto) | tauto ]]);
          replace (ds_insert s + -1) with (ds_insert s3 - 1) by (subst s3 s2 s1; dsred; lia);
          split; [apply RI_insert; [exact HRI3 | exact HK3]|];
          split; [apply CSTL_insert; exact HK3|];
          split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|];
          split;
          [ unfold ILREGS; subst s3 s2 s1; dsred;
            let A := fresh "A" in
            split; [symex_reg HR (11%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia|];
            split; [rewrite (Hfr 10%bv eq_refl); assumption|];
            split; [symex_reg HR (13%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia|];
            split; [rewrite (Hfr 14%bv eq_refl); assumption|];
            split; [rewrite (Hfr 12%bv eq_refl); assumption|];
            split; [rewrite (Hfr 16%bv eq_refl); assumption|];
            split; [symex_reg HR (17%bv : reg) as A; rewrite A; reflexivity|];
            rewrite (Hfr 15%bv eq_refl); assumption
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
                        | apply Hhb; exact Hi ] ] ] ]
  end end.

Lemma il_step : forall regs m s str,
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s ->
  let s4 := il_next s str in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x294)) : word) m s6u_rom)
                 (mkst R (if ds_lookahead s4 + ds_insert s4 <? 3 then ((waddr! (AddrU.f_fill_window + 0x348)) : word) else ((waddr! (AddrU.f_fill_window + 0x294)) : word)) m' s6u_rom)
    /\ RI m' s4 /\ CSTL s4 /\ LREGS R /\ ILREGS R s4 (str + 1) /\ ILINV s4 (str + 1)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
  intros regs m s str HRI HK HL HIL HIV Hnz Hbig s4. open_fw. open_lregs HL. open_cstl HK. open_ub HUB.
  destruct HIL as (I11 & I10 & I13 & I14 & I12 & I16 & I17 & I15).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vins & Vins0 & Vih & Vlook & Vsl & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & _ & _ & MS & MW & MP & MH & _).
  cellS Hz dsl_head C120. cellS Hz dsl_w_mask C88. cellS Hz dsl_prev C112. cellS Hz dsl_insert C5932.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells s6u_segs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells s6u_segs m HD 2 2 hs (pb (ds_head s))).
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
  pose proof (even_plus_shl1 HD X UHD2 ltac:(lia) ltac:(lia)) as EHX.
  pose proof (even_plus_shl1 PV Y UPV2 ltac:(lia) ltac:(lia)) as EPY.
  apart 1%nat 3%nat. apart 3%nat 4%nat.
  repeat match goal with H : _ \/ _ |- _ => apply hide in H end.
  apart 1%nat 4%nat.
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
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2))); RVal (EVar 36); RVal (EVar 47); RVal (EVar 35); RVal (EVar 48)]
      [(11, EVar 41); (13, EVar 42); (17, EVar 43); (14, EVar 44); (16, EVar 45); (10, EVar 46); (12, EVar 34);
       (15, ESub (ELit 18446744073709551615) (EVar 34))]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)]
      [ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_lookahead s; ds_w_mask s; pb (ds_head s) X]
      F. 5: l1sx_cut_sok. 9-12: (l1sx_go; ob_tail). 5-8: (l1sx_go; ob_tail). 4: l1sx_cut_fb. 6-7: (l1sx_go; ob_tail). 4-5: (l1sx_go; ob_tail). 3: ob_vb. 2: ob_pins. 1: l1sx_cut_sc. 13-18: (l1sx_go; ob_tail). 7-12: (l1sx_go; ob_tail). 1-6: (l1sx_go; ob_tail).
    all: try solve [rewrite I15; f_equal; lia].
    il_fin_a. il_fin_a2. il_fin_b. il_fin_b2. il_fin_c.
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EApp1 0%nat (EAdd (EVar 42) (ELit 2))); RVal (EVar 36); RVal (EVar 47); RVal (EVar 35); RVal (EVar 48)]
      [(11, EVar 41); (13, EVar 42); (17, EVar 43); (14, EVar 44); (16, EVar 45); (10, EVar 46); (12, EVar 34);
       (15, ESub (ELit 18446744073709551615) (EVar 34))]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 32); (44%nat, 32); (45%nat, 65536); (46%nat, 65537); (47%nat, 65536); (48%nat, 65536)]
      [ds_insert s; str; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_lookahead s; ds_w_mask s; pb (ds_head s) X]
      F. 5: l1sx_cut_sok. 9-12: (l1sx_go; ob_tail). 5-8: (l1sx_go; ob_tail). 4: l1sx_cut_fb. 6-7: (l1sx_go; ob_tail). 4-5: (l1sx_go; ob_tail). 3: ob_vb. 2: ob_pins. 1: l1sx_cut_sc. 13-18: (l1sx_go; ob_tail). 7-12: (l1sx_go; ob_tail). 1-6: (l1sx_go; ob_tail).
    all: try solve [rewrite I15; f_equal; lia].
    il_fin_a. il_fin_a2. il_fin_b. il_fin_b2. il_fin_c.
Qed.

Lemma il_loop : forall n regs m s str,
  ds_insert s = Z.of_nat n ->
  RI m s -> CSTL s -> LREGS regs -> ILREGS regs s str -> ILINV s str ->
  (ds_insert s <> 0 -> 3 <= ds_lookahead s + ds_insert s) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x294)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x348)) : word) m' s6u_rom)
    /\ RI m' (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ CSTL (fill_window_insert (Z.to_nat (ds_insert s)) s str)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r il_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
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
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x348)) : word) m s6u_rom)
              (mkst R (if (ds_lookahead s <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s) =? 0)
                       then ((waddr! (AddrU.f_fill_window + 0x68)) : word) else ((waddr! (AddrU.f_fill_window + 0x364)) : word)) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uC ()) [] "#//%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005OS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006ZS1B!sL$f1O2g007gS1C!so-2dsf4O4g0095S1Dg009PS1Eg009lS1Fg00:JS1Gg00;gS1Hf!u[&I!ss$=@S1JQ1Ig00=\S1Kg00>9S1L!v,/MQ1LQ!v#%NO2S1OO2O2Q1DQ1EQ!t-$>WS1Pf4O1O2!s:$!s2$Q!sk&!s%>:!t-%QO1S1RO1!s$'S1SO1S1TO1S1UO1S1VO2!t{$@5S1W!wB%@OS1Xf7g00AQS1YQ15!t>'!xW$ZO1S1[g00B4S1\g00BPS1]!sL$[O2dO3S1^!sy$C3S1_Q1Pf5!tJ$3g00D8g00E@S1`!u941!u<71!s/11!vV+aO1S1b!uN,!s<%cO1S1d!s<3e!t:71Q!sO5f!tc:1Q1c!sR1O1S1g!sT78!sJ1h!zYB3HFWO<!x^'h!sJ$O2S1iQ1E!s3$Q1KQ!y;&1!s%1!v#&jO1S1k!s2%lO1O2S1mO2S1n!wI$FMQ1`Q1eQ1fQ1gQ!t^RFp,1SO2S1oQ!{Z$GTS1pp,1Sg00H1S1qO2Q1m!yW&I:!t9\J!{Q%JAS1rp,1p!u=%s!tR$pQ!s:'g00KJS1tQ1Mg00KgS1u!sq$!sT%v!tZ&S1w!t]$MB!up`g00NJS1x!t],y!t]'!s:&Q!tA+!t>$OQ!t>cPYS1z!t>,{!t>'!s:&Q!up'Q`S1|!up-}!tU/S>!tUcTHS1~!tU+20!tU'~!wL+UOS21!tC/VX!tCcW`S22!sI$!tD%3!y'$pQ!s;+g00XfS24g00Z9S25g00ZWS26Q1H!v%'1S27O2S28!ti/\1Q!y=+Q!vU+!s,$g00]I!u/WS29O4!u4'LQ1RO1S2:Q!zM/2;!sC$!tH,LQ1TO1S2<O2S2=!ti$^Q!ti<Q!t023!sH/O2S2>!s@$!s8'Q1VO2S2?!s}$_i!s}C!w:&a@!v[1@!se$b\!tdIFQ1G!sf1AO2Q1JQ2AQ1OO2S2B!sv$d3!t]FpQ2@Q!sg$28O2f?Q!#<s3D!tH&WQ1<Q1XfEQ!#:7+8O1S2CQ1\O3S2DO2Q1_p,1SO1O3!sZ9M!sR&E!sR$g00eMS2F!#6n%!#7z1aO1S2GO1S2H!#7{%2IO2S2JO1S2K!t0;L!#8^&7O1S2L!s^%!tE'N!tE$Q!#6I$!t?-1!#9f,!s8/4O1S2OO1S2PO1S2QO!#:%22RO2O1S2S!t]>1Q!tU'T!tU&U!tU&u!x2-V!uGAZ!sL%W!sh&X!sh&L!#:/,2YO1S2Z!tX@!sn'[!sn&\!sn&NO1S2]!tQ@2O!sa%^!sa&_!sa&MO1S2`!sa=!vY%a!s\&b!u/0!w/%9O1S2!#=}%S2dO1S2e!sv>HO1S2f!sv&g!x@'!vl,g00ejS2h!t,&!t$%S2iO1S2j!wu%kO3!wr<G!sU%l!t/&m!u#,!w,&nO3O2!s$1g00fHS2oQ1=!s%$Dg00fbS2pQ1`g00gfS2qp,2fxfG!t;$;!{S4!zC5!s+/jO1S2r!tM%sO!z?0t!s51u!u,&vfFg00hhS2wO5Q!tL'0g00j4S2x!#EE$jTS2yg00k2S2zQ1PfE!v\$kOS2{!uK$lnS2|g00mLS2}!#3}$fEO1O1Q1FO2!#G@$!uE;2!u<3!u01!u,1~!u,%30!sv4!#BT&!u_231!sX&2n010!s#$20000fFQ2wO5!yU&!#4z20O4S3!yp10!xl'!{y&34O2S35!xb$!v/$!#4{$6Q15O1S36Q1WQ2xg00miS37!vp$o1S38Q36!zb-OO1S39!sx$Q!sB3GO1S3:!sB$g00oQS3;Q36O1S3<O3O3S3=O2g0101S3>O3S3?!t{,2f1O2S3@Q1XfIf1O2O3!#NS$i201rpB1120!zP%i211RpB0121O2f0!si,GQ!#7O>HQ2EO2Q!#6]3HQ2NO2Q!#5>3HQ2UO2Q!#4l3HQ2XO2Q!#4<3HQ2\O2Q!#3q3HQ2_O2Q!#3N3HQ2bO2Q!~n4HQ!~X$!~#1HQ!}d$!}W7!sc0I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[:I!u[7I!u[;Q!#4,,Q2pQ1`!~U+KQ2vfJQ!~i1Q!~d$Q2yQ!~Z%IO1Q2{O2Q2|Q!~K+IO!~K030Q!}#4J!}#-!|j/!|R+I!|R&36Q!{2+!{%%M!{%/!z|/!zw7K!w|:L!w|:L!w|:L!w|:L!w|:L!w|:L!w|:L!w|7L!w|<!sa/M!uA:M!uA:M!uA:M!uA:M!uA:M!uA:M!uA7M!uA9!z=>OQ2vfN!z=BM!z=7M!z=EN!z=CM!z=<Q!z=OO!wb:P!wb:P!wb:P!wb:P!wb:P!wb:P!wb7P!wb:!s_/Q!u#:Q!u#:Q!u#:Q!u#:Q!u#:Q!u#7Q!u#7!ya>SQ2vfR!yaBQ!ya7Q!yaER!yaCQ!ya<U!yaOS!wH:T!wH:T!wH:T!wH:T!wH:T!wH7T!wH8!s]/U!te:U!te:U!te:U!te:U!te7U!te5!y,>WQ2vfV!y,BU!y,7U!y,EV!y,CU!y,<Y!y,OW!w-:X!w-:X!w-:X!w-:X!w-7X!w-6!s[/Y!tK:Y!tK:Y!tK:Y!tK7Y!tK3!xQ>[Q2vfZ!xQBY!xQ7Y!xQEZ!xQCY!xQ<]!xQO[!vl:\!vl:\!vl:\!vl7\!vl4!sY/]!t1:]!t1:]!t17]!t11!wu>_Q2vf^!wuB]!wu7]!wuE^!wuC]!wu<a!wuO_!vR:`!vR:`!vR7`!vR2!sW/a!so:a!so7a!so/!wA>cQ2vfb!wABa!wA7a!wAEb!wACa!wA<e!wAOc!v8:d!v87d!v80!sU/e!sU7e!sU,!ve>gQ2vff!veBe!ve7e!veEf!veCe!ve<i!veOg!uv7h!uv,feQ!#|u&g!vY+25Q24Q25g010QS3Afh!#[0$v!wR+!sH-1lS3B!sH'!#cW'!sO63ES3C!sO'|!sO2g014^S3DQ26Q1H!sL$1Q27!sn-g015mS3EfhO1Q3E!t761u!sB$!tS0!s?%|!s?%!tC,O!#@x+!xo=lQ2vfk!xoBj!xo7j!xoEk!xoCj!xo<n!xoI!wA'Q3A!ss$!x/8Q3Bfk!x&BQ3C!sJ'!w}3Q!wx+k!wx5Q3Efk!ws>k!ws;k!ws<!u35l!u3Fl!u3Cl!u39l!u3>l!u3;l!u39!y~>pQ2vfo!y~Bn!y~7n!y~Eo!y~Cn!y~<r!y~SB!ss$!wTCo!wTCo!wT9o!wT>o!wT;o!wT:!te5p!teCp!te9p!te>p!te;p!te7!y9>tQ2vfs!y9Br!y97r!y9Es!y9Cr!y9<v!y9SC!ss$!w-@s!w-9s!w->s!w-;s!w-8!t?2t!t?9t!t?>t!t?;t!t?5!xE>xQ2vfw!xEBv!xE7v!xEEw!xECv!xE<z!xEI!v`+v!v`9w!v`>w!v`;w!v`6!s{/x!s{>x!s{;x!s{3!w[>|Q2vf{!w[Bz!w[7z!w[E{!w[Cz!w[<~!|zL3E!tn$!vD;{!vD;{!vD4!s]/|!s];|!s]1!vy=p+01AQ2vp+01@!w#B~!w#7~!w#D!t%,!w&>~!w&;p+01C!w,L1u!tt$!v27!tU$!v51g017Fg017cQ25O1Q!#5j&O1!|S%!v;$O1O1S3FQ27f9O!#ya$!#69'FO2Q28!so$93!#zv$!$59'3HUBO4!sV%g01:AS3Gp,1SQ2CO2Q1F!s\$:a!s\:J!$>n'g01;o!sL>!$9B'!sQ$=@!tU>Q3G!sT+!tU0>Q!s\C!$;}'M!s\,?`!s\Cx!s\6@!uC:23p+01HQ!$KGTp+01Jp+01IO;Q1Dg01B>S3H!$:'-p+01K!tF1+01JO9!sV%CDS3I!$#z&!t,-+01KO4!sJ%DPS3!t4$KQ!$54'hO2S3KQ1h!{@&J!t6+Q1q!s:0!$BV'!#Ih'!s?+x!s?;!w:+}!s?2!x1+!#3M$g01EUS3Lg01F]!vU3dsO4S3M!vr&!uG$!}6%<g01GhS3N!||$@!sG%f0O1g01HAS3OQ1?O1S3PO3O1S3QQ!sP++01Mf1O1Q!sB%!$$|&21x!}R$2!w\,KO1O2!s$3!#4;@N!#4;%M!#4;@p+01L!#4>5!s>&!#4AEM!#4AA!sp+!#4D:P!#4DE!zD5M!zD4L!zD$Q!z?;N!$=B$!xk%NQ!z,4N!z,6N!z,;N!z,;N!z,;N!z,4Q3LQ!yg/N!yg'Q!y;2P!y;4!y63N!y67g01Hc!vU3O!vU++01Ng01IlS3Rg01JGS3S!sTAO8!|3%KSS3TQ1`!sH'p!v},g01L_S3U!sD<MiS3V!sD<O3S3W!sD'!vO+!#4c%1S!zV&NO1O6g01P?S3X!sr,2zp!sG-4!u}'f1O3O9g01QIS3Y!t',!sx&FO2S3Zg01RLS3[Q!s%7g01RkS3\!#:`$]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3c!#9=+5g01SJQ25Q3Z!s+$!tK'Qf0Q!sO0i231z!{T$3f0p,1Sg01SfS3dp!$46$6!sb,P!u+$!t53TG!t%'!vS<PO1Q3RQ!v}+!sP@O6S3eQ!v{+Q!v{/PO1O4S3fg01UTS3gQ!x>+Q!x>'PO4S3h!{I$eQ3fO2S3iQ3gQ!y-+!sP1j!sP$hQ3iO2S3k!sP$T!sP8l!sP$jQ3kO2S3m!sP$!zs4Q!zs/P!zs$Q3lQ3mO2!ux$H!sW=!#3Q&P!#3Q@Q!#3Q-Q!#3Q4Q!#3Q5Q!#3Q:Q!#3Q:Q!#3Q:Q!#3QCQ!#3Q:S!#3QCQ!#3Q6p+01OO3!s$-7!{5-!$T7-Q2CO2S3nQ3_!#9?+PO1!zg&Uo!s<,Q!|^%oQ1\g01WCS3p!|5$;g01W_S3qO1g01XKS3rQ!s3'kS3sQ25f!#C'$YIS3tQ25!sB$YgS3ug01ZKS3v!s;'[6S3wg01[US3xQ3xg01\5S3yg01\US3zQ!sQ&Q3wQ!sG$Q!sB$]9S3{!sB;]S3|!#Eb$^HS3}Q25!#3L%~g01^kS40g01_RS41!sA$3O2S42O4g01`5S43O7S44Q!t,9Q!t$$Q42g01`US45g01a<S46!v7$!t9%MO2S47Q10Q19O1O3O4Q!s{%8O7S49Q3OQ3xO1Q49O8S4:g01a_!t:,yO2S4;g01bAf0f2g01c3S4<Q2xg01cMS4=O2S4>Q1!$CP$1cmf0f2O2Q4=O3dg01dY!ug%f!tI$S4?i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!$Ti%f0O2S4@Q1Jf0Q!$hA1f1O2S4AQ1Jf1!$Tw$4BO2S4C!{'-7f0!ys,S!ys$4D!zx%2i287__arith!tU$8i29;liafast_de!ty%9!yk$e8S4E!#HJ'g01eQS4FQ1NQ3oO2!$d$,:O1S4GO2S4H!#Hd%!s\'o!s4$!st$fZ!#A9%RO1Q1LQ2iO1S4I!sB$g<S4JQ1J!sH-4IO2Q1EQ4I!s;,O2!#C1+!sJ'O3!s:,S!s^'2xQ!sv/T!sv7T!sv%!#Dh>Y!#Dh%XQ2wO5S4K!#Dk5f!#D[3W!w7%L!{r%4MO1S4N!#Dd<X!#DdEW!#Dd>[!#Dd8S4O!#Dg,1!v+,U!v+&g01g`!u,,V!u,%P!u,$g01hBS4Q!x6&!s<%3Q2}!s1&!{n$M!w-$!sJ'!so+X!so%R!sY&!w#?]!w#&\!w#&S!w#5|f2O1!vZ;\!vZF[!vZ?_!vZ;T!vZ1!uX1Y!uX%U!uX$S4Vg01heS4Wg01iFS4Xg01jOS4!#8e&[g01kVS4Z!u%$g01l[S4[!|-$8Q25!#@V$8Q25Q2J!s/&!#;h'!s5&x!s51z!s51~!s50!$ej'!sE'!#Wa&!s6'|!s62!vE$Z!s6,!u]'!$[L$4\Q3;Q25O1!#;=/!s$+g01m8S4]!s0$n@S4^Q3A!sx+C!s0+B!s0'!#XW'!t-$O4g01oFS4_O4S4`O3S4ag020KS4bQ3>g021TS4cg022FS4dQ2dO1S4eg023OS4fQ!#F$9!s%pcO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O4S5:Q38Q4Xg024XS5;Q4fQ!sq%<Q1FQ3cQ4fQ!si%=O4S5>!sU%Q!w6'5aQ5=Q4dQ1FO1O4S5?!sG26SS5@g027ES5AQ2YQ5=O2S5B!sZ/C!sZ&5;Q5=Q2CQ3_Q!wt%!tw%DO1S5EO4S5F!t+/Q5@Q5AQ4Gg028NQ1NQ5EO2S5GO2S5H!t//IQ3;Q4XO1O3S5JO3S5KO3S5LO3S5MO3S5NQ1\Q3pp-0!{{$!s%$3;Q3qO1Q!#A~'29WS5OQ25g02:5S5P!{O$f1Q!s;$Q!#BA$2O2S5Qf3!s;&!s+&!sQ&3!sK&3O2S5RO4f3!sA'O4S5SO4O4S5TQ!#B|%Q3u!#@|8!#A;@Q4!#A'&4IO2S5U!#@y%!#@q'!s}9g02:SS5V!tAV!#C8$1Q1b!#a=$2;7S5WQ3~!#BC&5X!shH4O2S5YQ!sa1ZO7S5[!u3BQ!#Ej8!tDA3~Q40Q5Y!t9+\g02;^S5]!s[7f5O6S5^O7S5_!t\,!wQC0!wQ&2dO2S5`!t9&O8O8O8Q4;Q4?!#D/$!#C{$!#Cr$!#Cj$i2:4__x!#9P$:i2;4__x3!s4$;i2<4__p!#D<$<!zt01Jf0!#@N$!#Bm&f3!#9q$5a!s6&!#BT$S5bO2S5c!#D[+!zT$df5O2S5eQ1Ef3!u,$!#;6'!s+/127!s+$:!s+$;!s+$<f0Q1J!#8a+!#UP$5f!#EP$5gQ3GQ!#DA$5fO2Q4HO2S5hQ5f!#9L%\O1f6f:p+01XO7!#EG$!#E8$Q1Eg02<BS5iQ4`Q59O2Q!s1%4eO2O2eQ!#<-+!sG$:O4eS5jQ4WQ4XQ4aQ5>Q5Mg02=GS5k!#<6&25Q2oQ3r!#bI$5lQ5l!#>U&>Q5lO1S5mg02=eS5n!t,&]Q1_!#Os$cO4g02>fQ5lf0O2S5o!#FH&g02?HS5pf0O1!#Vo+3O2i2=2bs!w{$=!#>q%3g02@ES5q!u5'!#WO2!s/+f:Q!u0$!#PB,5!#?R&!sI'0O!y7%3!#4}$Q!#4z:Q!#3kD!}%/!{KB5WQ42!|S+r!{?C!{7%!{/%!tp,4EQ5b!z_&1!z_&sO2S5t!s;'f1O3S5u!zA;f0Q!yc&!vO+O4!y[0!#n=-!#KV%tQ2Cg02APS5vQ3c!#Ts$S5wO2g02B0S5x!sY,5w!vtq!#4wO!#RZAg02BSS5y!wX&!#RR%!$pP,!$rI$!}G%zO2O3Q40Q!#S#$!#Rt%l!#;d${!x7+|!#9%-!tdX!#:'%!t5,;O3S5}!#5[&7!#5[D!yB95tQ1DQ4A!%#U$f1Q5zO!%2O%5~!#R]-2O2S60Q1Jf!#3u$!#4{3!yZEp+01PO5!y_/O3O6O8Q3ZQ!#bI,2oQ!#3G-5mQ!#3:'\Q1_Q1pQ5iQ!#IM$]Q!#IH~!#IHW[O!#IH3[!yD$61!#IH@Q4]O3Q!#I>'!sn$C!s0+B!s0'!#I>'!s|&2O4Q4_O4S63Q5<!#U_$2O!#6U$Q!#6I+Q!#6D%5iQ63!#Di$64O3!#6;%=!#8H5>O4eS65!#8H,?Q5L!}p~!}p,!#?RB5!#5},66!su'g02C6S67!szU!#6y$!#Aa+68O6S69!|d_J!#[{&6:Q5bg02CZS6;!#>@F!|I6fG!|F1!#e%%25!#=R%5=!#=]+!#Hz%2S6<O3O1!xE4?!xE$=!xE-CQ5KfD!sw1BO2Q6<O3!se4C!se$>!se-FQ5JQ!#<e+Q!#eR$4\Q4\f9!#<X%4\Q!#<R'6!#<L:!ya4!#Ih/!s632!#J672Q5QO4f2!#J++O4O4S6?!zTD!#H}85XQ68O7S6@!zs+!#=-JQ!#<}+s!#<h%0!#_~%S6AQ!#<n6!xi'f:O3!#<_24\!#<Y-Q5vQ3_!#<T%6BO2Q5xQ4\Q6B!vq@!u~E!u_-4:!u_P6AQ4CQ1DQ!#8v&!#dq$!{S;!ub,p+01X!#?H0!#8g%!#8YE64Q2C!#5G$_!#5G>EO2!#5D?F!{>$C!{>-!#RI'!#R0238Q3qg02D7S6Dg02DcS6E!#>y$ELS6F!s1%F!~l%h!%3a$2S6Gg02FVS6H!sj$]O2S6IO3Q!s6&\O2S6JO3g02G?S6KO2S6L!t9%Q6L!x7'O3O3!|-CQ!{d1S6M!{bDZ!#78B!|+:68Q5ZO7S6N!#BkY5\Q!#P294O6S6OO7S6P!t&+68!#OUF!#7:,!#O7,5s!}@&5bO2S6QQ1DQ5df4O2S6RQ5a!#7@E<f0Q5gQ5fQ5hf2!zv'6S6S!}b0!#6F/H!#6F%S6T!z14IO4eg02GkS6U!z3%O2S6VO6!s$,g02HLS6W!s^/!#[$%:Q5NO3O4S6XeQ6Xg02ITS6Y!so$!t6'\Q63O3S6Z!s['I!s/'!#[E&!#[x+!#\]&!#]/'5:!#[2+!s$'S6[O3S6\f0O4Q!te+\Q63Q6\O4S6]eQ6]g02JcS6^Q!#fu$!#fr$^Q2DO2S6_!%4M9!sJ&EO2S6`Q2KO3S6a!sG6NO2S6bQ2SO3S6c!sG6UO2S6dQ2VO3S6e!sG6XO2S6fQ2ZO3S6g!sG6!}B$hQ2]O3S6i!sG6_O2S6jQ2`O3S6k!sG6!yz$lQ2eO3S6m!sG6gO2S6nQ2kO3S6o!sG6mO2S6pQ2nO3S6q!sG53!zx$r!#k7+\!#k7$S6sQ3pO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|!#|M$FQ6^Q6aQ6|p+01B!s4$cQ6{f}!s1$eQ6zfy!s1$gQ6yfu!s1$iQ6xfq!s1$kQ6wfm!s1$mQ6vfi!s1$oQ6ufe!s1$qQ6tfd!s1$sQ3pp+01VQ1\!#=8$!s$3!ug,!yG$!#Ih+^!#Ih~!#IhX\!s6+5f!#IY@S6}!#I\1!sb$C!s0+B!s0'!#I\'!xE%4S6~!#I\$70Q5<O2!|L16`!vB&70Q4fQ50O1S71!sL4b!sL+g02K>S72Q5<Q4dQ2RO1O2S73!sY4d!t#16O1S74!sL4f!sL-dQ2YO1S75!sL4h!sL01NO1S76!sL4j!sL1MO1S77!sL4l!sL-e!sD4n!sD,72Q74!td$j!uZ%8!sT4p!t@1!%J''79!sQ4r!sQ,5!sD'3p!$-+2!s$%S7:eQ7:eg02LGS7;Q70!}q&8g02MPS7<!#>h$N0S7=O2S7>g02O9S7?Q25Q7=Q2CQ5<O4Q38Q7>Q!s=+1MQ71!s=52MQ73!s=6TQ74!s=6WQ75!s=6[Q76!s=6^Q77!s=6aQ4e!s=6fQ78!s=6lQ79!uE6[Q5!s=$;Q7>!|H<7@O3S7AeS7BQ7AQ6^!w\$oQ1Jp!%UE0!s%~!s%OU!#[l&!s$;S7C!sIC!s$AS7DO1S7EO2S7FO2S7G!v1$!%\6&2JO2S7HQ1JQ2JQ!sM%IO2S7J!sM0!%gA,7KQ1J!#6>+!sY%LO2S7M!sY'y!sH$x!sH0NO2S7O!sH'{!sH$z!sH0PO2S7Q!sH&2!#iQ$~!sH0RO2S7S!sH'3!u'$!#72'!sI%TO2S7U!u21!$U4'2S7V!s}$!#7W'!%W'%!$0U$7WO2S7XO2S7Y!sh1|!sh-Z!sh$|!sh2T!sh%[O2S7\O2S7]!sh1Pp+01]!sh%^!$'u+]O1Q!s[%_O2S7`!s[1!#[`&]!t'%aO2S7bQ1JQ7aQ1LQ7CO1S7cO2S7dO2S7e!#=i$7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7o!|3$oQ7F!#w9D!#eG~44Q5^O7S7p!#Ph+4!#YQP!#IC$S7q!u:0!#cC&f4O2S7rQ6!#piGS7sf!%kD%!#3@7!%W{&!%aG57t!#dK&7u!#q9+!x;+_!sK%v!#qH&7wQ7vp,1Sf=p+01WO6!#JF0!w[~!w[D5^!#^P@!#iw17t!#i`&!#iM'O7S7x!#weL!#|8&!~'%y!#_P&7z!xxY{!xx5f4!#i<'!wo+O2S7|!#W4$!tG%}!y9I~f0!|I$!x0@O4S80Q6^Q7JQ7n!s/$HQ7I!xG~!xGF!#dj@!#o4$hO2Q40!#dr+!}V$!x9I3~Q40g02OY!y602IO2O3S81!#},,!xCT82!~=61EQ1hf1O2f4!$>H$1FQ2Ff2!tA$S83!#nGB!x@&84f0Q1n!x@'2sp!xA%X!}K~!}Kt!$%=$!}8-!wzI81Q45Q!}&+!wbY5!}#:f1!|w&Q1JQ83!|u$!wXI6f0Q1i!wXCO4S87!|j$MQ7m!s/$KQ7L!wo~!woF66!|A1!#:nY88!{W66:!{P$!#:kI89f0Q1w!vd%!#CB'!vh%V!vh1S8:!vT+!s%%!tI,!#c\&Q6DQ!#cR&P!#Ke%PeQ2!$Nu$!#c2&^O2S8;O3!sQ%Q6IQ6JO3S8<O3Q6KO2S8=!su&8=!#c@-S8>!#cCB!s+%R!#cI-f4!#lX74!$7h%4O2S8?!sM%!$7h'8@O4O4S8A!#d%e!#70}2:O2S8BQ40!$6w%2LO2S8C!#7>'!#dJ86O6S8DO7S8E!#3pZ!t#97O6S8F!#>XHg02QNS8G!s4$7Q8CO3!#>`48H!#g?s8O6S8I!}3-!#?%$O8O8S8J!}<Oi2>4__x4!s4$>!}J%i2?4__p!#m>$?i2@4__p!#t[$@!|F9!#h#$!#r>$4!$MS$5bO2S8K!#:]%2!~/$f6O2Q1Df8!#@3%3!&3?$f5!#6:$!#6A%!$&M&5O2f:O2Q1Jf5!#6Q3S8L!s51M!#3'?>!#31$!s+$?!s+$@S8N!$8p$7v!$8a$8OQ1sQ2=Q7w!#MZ,!#3X-5!#3Z$Qp+01Vp+01[O<S8P!#7Q0Q6^Q7OQ7lQ6^Q1yQ7N!#~mC!~8/Q!$Bd-!#x?33Q!$Bv$!#wp\!$A0F7O2S8Q!#~M08RO7S8S!{1D!t,@7!#BQ0!#91ZS8TQ!#9$/EQ1Mf1!#9$ES8Uf0!#8w&x!#8w',3PV2!$#E0S8V!#8x>!#7l4!x,'4!x,7!#7y&!#7F/Wf4Q!#7K&X!x@C8R!wAC!wcE!#6%D!#4Z[!#GWDQ8Q!xf'!#4i3S8Y!#4l&Z!#?&S!#4d%!#4\$!#4T$Q!~:$8OQ1y!~/8x!~/6U!~/+[!~/6QQ7k!~/${Q7P!~/&8TQ!ye/z!ye-HD!ye4\!ye[8W!~g6!yP,]!yP~!yP+!#N#]!#gq%2S8^!#=z+1ZO2S8_!y#+D!$OwC!tQ;!#=AJQ!#=<+_!#=<5!tL+!zH,`!zHg!#;v;!#;a'!v?&!#;f'!#:w2a!#:wR!{`&{Q2?!{`$|!{`/z!{`1!$gu$!{`+b!{`6SQ7jQ6^Q20Q7R!{`&7qQ!#\0+!$Ej,!$A/'8c!{|'~!#H\-S!#Px~!#PxU5|O7S8d!#A}1!#L2Te!#P#75~O2S8fQ!#YgI8gf0!w+$!vWEO4S8h!wd$UQ7i!wd$3Q7TfD!#3j>!w#&!#LQ/!#L<&`O2S8i!s:1_O2S8j!s:&8;Q8<!#nE$!#LM%k!#LM&k!$0g>!#4c/6!s648?O4!#;n4!$9~+RO4!s\,!sb2!#Li$6O2!sJ$!s4%5O2!#|&$S8l!#Le~!#Le'!#4%E!#LC$rO2S8m!#5U&kO2S8n!$Lf%!s9%bO2S8o!#AQ2!#<ttn!#<t7!uVW!sw&m!u&a!#LQ99O6!#8#JoO3Q45!#[Z8!tYQ!#N/;:O6!#N+7!#8x$p!#8xTi2A4__x5!s4$Ai2B4__x!sT%B!#9<J!#9B'!#N:'6!#N:+!#My%!|/$!#am$!#Mn&7O2S8qf9O2Q8qQ1Df<Q1J!sR%7!#NE/8qf>!#N>$7!#]i6!s+8S8r!#:NEA!s+$B!#:Z:23Q2BQ7wQ2AQ2@Q28Q7v!#ub+!#:Z&!%;;$p+01Op+01R!#:d$@S8s!#:d5YQ7!#6/$VQ7X!#hl~!#hla!#XW%!#hd8!#_IZt!#gz82:!#gz'!#_PJuf0!#Gw%7v!#Gz+!#Gl%!#gm~!#gmx!#\p%<O2!#guQ!#r+/W!se,!weXv!#g}<!ti$2!#qs%W!#g|Jwf0Q2;!wlH!|,&]Q7g!s/$ZQ7\!|,~!|,d^!|,vx!|,9!#Hg&!|2Syf0!#HI%7v!#HL+!#H>%!|2~!|2~5Q1V!|2a[!|2bz!|2=!&xv$!|2&[!|2K{f0Q2>!wlH!|2&`Q7f!s/$^Q7_!#Lw5Pp!$%6$!t_$!t#'!s;'!t#%Z!xm7Q8zQ!t]$!$/s-_O1!skJ!tl&eQ3p!s/$bQ7d!yn3!$Wi_!ykQ44Q6O!}K]<S8|!u-,6A!$-\%3!}6E<S8}!#>}$!vT$!vJ%[!$a&1!v6~!v6B6OQ48!|IXc!|IY<S8~!vh2f3Q4B!|9+c!|9B<S90!zT+7v!zM'!vw8O4!$KL,S91!$KO5!#EU%g02R1S92!$KQ%_!$KQ~!$KQX]!s6+7aQ!$n+N!s_$C!s0+B!s0'!$KN'!&<d$!$n%%93Q4~O2S94!#~v$94Q7E!#oh'!$;+&92Q93Q50O2S95!sO&5!sO>1O2S96!sO&6!sO>2O2S97!sO&7!sO>3O2S98!sO&8!sO>4O2S99!sO&9!sO>5O2S9!#r8$Q9:!sO>6O2S9;!sO&;!#BG$!sO87O2S9<!sO&<!#9d$!sO88O2S9=!sO&=!sO>DO2S9!#Ll$Q9>!};%2!$Km<9?eQ9?eg02S6S9@Q93Q38Q7<g02T@S9AQ2!uk$BQ7?Q!s4$Q4~Q7EO4S9CQ38Q!s@/50!s@&D!s@41!s@&E!s@42!s@&F!s@43!s@&G!s@44!s@&H!s@45!s@&I!s@46Q7WO4S9J!s@47Q7[O4S9K!s@48!s@&L!s@4DQ7cO4S9MQ3;Q9BO1S9N!|y9S9OO2S9PeQ9PQ6^!}d$!wy'!}7+_!}7+_!}7+_!}7/!$?D$9QQ3\f0O6S9R!xP&RQ1LQ1QO1S9SO!$k7$122S9TQ1D!t:Q9QQ3[Q3\O1!t0%U!t0&U!#@6%!t$'V!t$X]!s{%W!s{&W!s{2X!s{X^!s{%Y!s{&YQ!uz1Z!$G_$9[O2S9\O2!$/8$T_S9]!t',f0!$m-%2!tN/g02V8S9^!sN1S9_!t9&_!t90eQ9TeQ6^Q9VQ9\!t5%WKS9`!u0,!t5<XdS9a!sN1S9b!t5&b!vE0eQ9V!t5%XQ9[Q25Q9`!v0,!t09Q9a!sI1S9c!t'&c!t'3X!t'%Z!#~2%9]Q9Q!s|;^!sB&S9d!su&d!v13Ze!#<I,!xN2g02Z7S9e!#<;%a!#<;~!#<;X_!s6+7v!#<;O!zo=!#</'f!}}%3S9g!v[&g!v[0!{s39eQ9f!}T-3S9h!s_&h!x30!s_:]!sZ%i!sZ&i!sZG^!sZ%j!sZ&j!to1!#9F+S9keQ9keg02[=S9l!x@&`!x@~!x@Z^!s6,!$Ns&^O1O!%0gP^!xL+^!xL+^!#7P-^!#Aa/mQ!#9013\Q9S!$^E$!s=0!xJ%Q1V!sB6]!s=9^!sp%!#9o+S9nO2S9oeS9pQ9oQ6^g02\GS9!%&}&`Q9fQ7?g02]PS9rQ2xg02^WS9sQ!%Pv$2CO3S9tQ3>O4S9uO4S9vQ1DQ!sh3Q!sc$Q9s!%P7&:O3S9w!s^&xO4S9y!y:$Q!%Cl/1DQ4@!y}$!$T+$2C!$S4&9z!#3m%3Q!$W^$9z!#Q_1!$S{7a!#;]${!sm+|Q9{p,1Sf?p+01Y!#W[~!#W[;!$RwJ!$Sl12CO2O3S9}Q40Q!%=4+!#VsU!#Vp27|!w:%f2!%oF$9~!vL$!#VmF!$Rh$!vuAO4!%<r1!#3Q'!%<[$9fQ5<O2S:0!%bd&!t\$Q:0!xo,O2eg02_^S:1Q9fQ9tO2eQ2xp-0g02`dS:2!z1'uO3g02aAS:3!zR-g02bFS:4!sL-S:5O4Q!sv%:5O!%bh-101eQ9v!#;5$y!#V~%!u%%3n!tn+!#3{+:!tt&!yW~!yW0p!yWI!#tu$9!yApr!#8T&~!y7L8c!y7%!#~8+!y<$U!}3~!}3=!$%J,!}3O3:!$]y'!vmo8f!}0+!y[+!vtJ20!vtGO4!||7=O2S:6!#3X$!||+6!tQ,O2e!|#&9w!|w+Q!|r,xO3Q!|m0Q!|h,xO3S:7!|h,7!|h6y!#D$&g02bcS:8!sq/38Q7<!st%O2S:9Q9uQ38Q:9Q9xQ3;Q:9O1S::O3O3S:;O4S:<eS:=Q:<g02cmS:>p,2fxQ1`g02e:S:?Q4jQ38Q2xQ3>!s/@;Q2x!#=~+S:@Q38Q1>Q7=O1g02fFS:AQ5=O1!s>-Q:AQ5EO1Q3;!s9'!$R-%:BQ7@Q9OQ:;p+01bQ!#@z~!#@zQ`O!#@z3`!#@zDS:CQ4]!#@{+!sl$C!s0+B!s0'!#@{'!sz$O4S:DQ4_Q2u!%ry%aQ2wg02gLS:EQ4dQ31O1S:FQ38Q7=Q4f!#@z$!s4,!#A3$O1S:G!s<&7!sE/^O1S:H!s7-_O1S:I!s7-`O1S:J!s7-aO1S:K!s7-bO1S:L!s7&5<!s@,4gO1S:M!s@'9!s/'!tX'5B!sR-k!u,/4l!s40m!s40n!s40o!s4+73!s/'4!s/'5!s/'6!s/'7!sa'e!s8'8!s/'9!s|-x!t20y!s40z!s40{!s40|!s40}!y+%!{?$3!s$GS:N!sC?OQ3;g02hVS:PO1Q3[Q5DO1S:QQ!#F?$!#[~'!#[m'!#[\'!#[K'!#[:'!#[%'!#Zp'!#Z_'!#ZN'!#Z='9MQ!#H<4!$r@$7D!yv%R!#HI<!sB8]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=84g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=%9!}C>!s$_S:S!tA$rQ9t!s/'wQ3;Q9r!#;F&TQ3;!#=b%9rO2O1S:U!sH'Q38Q7<!s%'=!#gm$:VQ9AO2S:WQ7=O2S:XQ7?Q!s4$!s/$VQ9AQ7?!sV%!#Pi$O4!%NY%E!uy%!sYB<Q1FO4!%]U%=O4Q3;Q:XO1S:Y!u&%ZO9S:[Q6\Q4<!#i]$i]S:\Q3r!%F'$2S:]!t#$!s9+Q!sU$O4S:^O2Q1WQ:]g02jgS:_Q1`Q!#?e$4=Q:@Q:Bg02kiS:`Q2u!#>[$g02m6S:aQ25Q:CO2Q:;O5S:bQ!%GD&8Q:^O3dQ4>g02mVS:cQ16!%nq$6f1O1Q1!%96$6f2O1f1f0!%oE,n4S:df3f2O2Q!s/$1O2O3S:e!#E4$!sN%Q:d!'Ut$!s/%0O2!sh%16f3O1!sA$!&/r%S:fQ:e!sB&4O1!t$$!sB&g02n^f2!tO%f0n20!#C{&12!s-%0i2C2b!#Tt$Ci2D2b!%un$Di2E1n!s1$ES:gQ!uW4:fpB112C!s+$D!s+$ES:hf0Q1;Q2vQ1_Q2uO1S:iQ4<Q25Q2u!wO%!uR$!sK%!uT$Q1;Q:iO2O3dO4i2F1HpB212FS:jf4f3!u4&L!&4M-g02oBS:k!#]L%c!#]L~!#]LXa!s6+9{!#]@O!s_$C!s0+B!s0'!#CC'a!#]@-:lg030HS:mQ:[O1S:n!z$%DQ!']o&Q!']j$31MS:og032VQ7@g033_O2S:pQ:nO2O2Q3>O3S:q!%A&%!&6s'ef!|j$rO3S:s!#Lk,0!wK$34cS:t!#JD%bQ:lQ:[O4!&924c!#E7%!'3r$S:u!&92,!%B:$!u>$5hS:v!u>&wO2O1g036kS:xQ:l!se$g0383S:y!sJ&zO3!&9K%!#cZ$!zk$!&>h2!y;+d!y;~!y;Zb!s6,!#Ie&b!#caSb!yG+b!yG+b!yG/b!yG0{Q!y:0!xa5f!#4=&|!x^2Q!xY+cQ:{!xY:d!xY&c!xY&}!xY5{Q!xL%Q:xQ:{!sv&!x:9!&?y@e!t:&d!t:&~!t:-32!s@,O!&?[?!'nf$!&?[9g!&?[9;0!z,,S;1f0!z+3f!z+~!z+Zd!z+5d!z+Td!z++d!z++d!z+/d!z+/;2!z+Chf!v`$3O3S;4!z/<eQ;2!z/:f!xs&e!xs%;5!z/4;2!z/-;!y-$e!z/5!x+0g!x+~!x+Ze!x+5e!x+Te!x++e!x++e!x+/e!x+06Q:nf1!x+51X!#@C$S;7!x5&i!s5%8O3S;9!x5<fQ;6!x5:g!x5&!'A~$S;:!x5+1!x5'6!x5/6!sS%!x52!#36@i!t2&h!t2&;!#363h!#36Eg!#36>k!u~%<!#396=!#39->f0!z,,i!z,~!z,Zg!z,5g!z,Tg!z,+g!z,+g!z,/g!z,0?Q:nf3!z,86!vv%!w,'l!#:B%;A!z&<!%ar&j!vz~!vzZh!vz5h!vzTh!vz+h!vz+h!vz/h!vz0B!}-:j!{z&i!{z&C!{z+4!}-'B!}-/!t6$i!}-4!wx57!wx%D!wx&m!wx'E!wx<j!wx&k!wx~!wxZi!wx5i!wxTi!wx+i!wx+i!wx/i!wx0F!wx:k!wx&j!wx&G!wx+5!wx'F!wx/F!sS%!wx0!#5~@m!t0&l!t0&H!#5~3l!#5~Ek!#5~>o!y4%I!#5~6J!#5~-Kf0!yp39!sb%LQ;IO3S;M!yg<m!yg&n!yg~!ygZl!yg5l!ygTl!yg+l!yg+l!yg/l!yg0N!yg:n!x]&m!x]&O!x]+8!yg'N!yg/N!sS%!yg1!w>/n!w>&o!w>~!w>Zm!w>5m!w>Tm!w>+m!w>+m!w>/m!w>0P!w>:o!w>&n!w>&Q!w>+9!w>'P!w>/!u7$n!w>/!}}@21!t-%20!t-&R!}}3!s@&!}}Ao!}}>23!#M5:S!}z,f0!y0+20!y0%21!y0~!y0Zo!y05o!y0To!y0+o!y0+o!y0/o!y00T!y0922!x$&1!x$&U!x$+<!y0&!ve%2!ve~!veY20!ve420!veS!sk%C!s0+B!s0'!ve'!sy%!ve+V!|4/V!vW%!|40!v~33!v~&2!v~&W!v~+=Q1_!#{>$;X!sH,O3S;Yf0!{8$2!su&!s[3!w[+3!w[~!w[Z1!w[51!w[T1!w[+1!w[+1!w[/1!w[0ZQ:F!w[+!zl&3;Q:PO1O3S;[!wc<4!wc&!x,%S;\!w-+>Q!w[%!xG'!#3}$ef0O1Q;YQ:gQ!#hM&32Q;X!#hE%31!#hE132!#hE';X!#hE%!#h@%;]!#?M&Y!sP$1Q1\Q1]!s2%!+e#$;^Q;XO3S;_Q5kQ1<Q;XQ1<!u=56!u=&5!u=&!sC+f@f0!s?,O3i2G1b!yq$GS;af1Q32f0O6!sx55!sx&4!sx&b!sx+?!#7v%!s@%O3g0397S;c!#8k=7!ss&6!ss&d!#8k36!#8kD!yR$1S;e!#8n:9!#8n:f!#8n&f@Q6^!|a'!vB-!tS&5!tS-!+I33@O4S;!&72/f@!&5:$;h!tr,4!#:_$S;i!tr01XfB!#Dw$j!t{&8!t{5S;kO2S;lO2S;mf0Q6^Q;gQ;lg039QS;n!t_1!vT$f@Q3=p+021f8Q4>O9!s[$iQ;k!yF&!t;%6!tw$!s6$WQ1<f0Q;e!&LO%G!#=~$;hf8Q34!{+$xQ37Q34Q3=!#]C$O6!uB%f:f1g03:cS;of1Q3=Q3=Q4>f0O5O2i2H2Hr!sy$H!s+$0O4O4S;pO4O4i2I3Hm!%,P$I!{d%i2J4__rc!s4$J!sX$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#sT%!sF$Fi2L3Hf!tA%L!sSEM2H!+KX$M!sRC!yB&!sL&0!sL-122000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hf!%Cm$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc0!s4$Si2T3Hs!v$%T!#BD5!'%4/!#M%$!'$n'!'#v-e!sbC!'%p&Q4=O!'%qD!t%0i2U2A!v>%Uf0O1Q3NQ4VO1!&KT,!&yT%!&B},!&C7'!&CI'!&wz,4=Q5@Q!&wb/;q!#{8'3S;rO3S;sO3S;tO3S;uO3S;vQ!&lW1;uQ!&[G1;tQ!&V:1;sQ!&Ue1;rQ!&M_-!tF,!$uY3!%CV08;Q6FQ25Q6GQ6JO3!%C5&;w!sP&;wQ!%C56!&LOD!&[Z95ZO6S;x!$EgB!&LLD!&Kj-9O!&Kj^!&[i&S;yQ6QQ6RQ5aQ!&[~9!#51&!$v7/Q!&KT13NQ6T!&[M4;qO4eQ!&K30Q!&K-9;vO3O4S;zeQ;zQ!&K%$!&Jq';qQ6[O3S;{!&J25;{O4S;|eQ;|Q!&7^'7GQ7oQ!%|h-!%s#7!%oTF8=Q8>O3S;}!x{+!%mID!x_-!%h>P!s+$!%S-K;yQ!%fWU;~Q!%ekE!%`n@!v+/X!|%Z8RO6S<0!vH,!%]rh;~Q!%]9E!%\^@!uU/!%\/C!u9/`!x[~yQ!%X;TQ!%WZ<!%S$`!%R>/!%S:7bO2!#6j,!s:%aO2!#6r'!#6f-O3S<!$U8+!%QRD!|n/p!w9ZA!s+$!%JlQ;yQ!%I8`Q!%HM3!%+|3!$|[%Q!$x\%!$e|$:=Q:<Q!$R4+Q!$R/I4=Q!$R/'S<2!w3'3Q!$QN3!$O<$!$Nb5Q!$N]$2~O1S<4Q:O!#NW&Q:QQ:SQ:TQ!$=h,:ZO9S<5Q;{Q4<Q!$;m3!s@$O4S<6!$;m&Q!$;h1!tj%!$;B/<6!$;B$Q!$7I<Q:kQ:lQ:mQ<5O1S<7!$4G7Q:oQ:pQ<7!$43+<8Q!$3q3Q!$3l0<5!#Yl'!$3R7Q:v!tD&9!$-#'!$3H$Q:y!s@&:!$3CI:{Q!u20<8Q!$0$B!tm/!$/f7!te-!$/f%!t]:!#EU5!$/L00p!$/L-!$-T-!$-Q-;2!u:4!$'3B!u:-!$&q8!u:,!$&q&!u:4!tL'6Q<7!$#m,<8Q!$#JB!tL/!$#07!tL-!$#0%!tL2!vX6!#~n0!vX$!#~n'!#}s-!#}p$;?Q<7!#zl,<8Q!#zL?;B!u+0!#w-7!u+-!#w-%!u+3!t:,!#vf>;F!t:0!#sH7!t:-!#sH%!t:0!v>7H!v>4!#s-'!#r3-!#r0$<8Q!#qq?;N!tr0!#nS7!tr-!#nS%!tr1!#nS0;P!sx0!#k57!sx-!#k5%!sx-!uj7R!uj3!#js+!#i{<;T!tX0!#f]4;V!tX/!#cY%!tX0!s`%!#bb1!#7x$;p!#c?-<<!#c?D;ZQ<4!t=$!#_~2!#_d/!t$%!#_d6<<!#_d/0Q<;!$I'&~!#_d20!#_d'<;!#_d/!#_a/2~!#_a+2~!#_a$<=Q<;O3!#Y>%<;Q!#^m$0!#^m,!#^S0!wV$!#^S&Q!#^N4!#^400!#^4/!#]9F!#`V/Q;mf0Q!#YT$!uG$!#YM%!s+$!#YE%!s+$K!#X<GL!sLH!#Y0c!tl$N!s+$O!s+$!#Jg$Q!s+$R!s+$!#P&$!#XUD!#WR=!#XUK3>O!#XUQ!s/$Uf0O1n10212G12001021112N1112E!u5$G!s+$0!tW7!'`y6Q4=Q!'`XG!'_`-ei2V2Ll!s5$V!$RI$!'bc,UO1O2!#X0&!#S^&W!#{q%X!#ug~!#ugXV!s6+4P!#u[O!s_$C!s0+B!s0'!#u['V!#m?-<>O3S<?!#\n%4cQ4eQ59O4S<@!#[I:2!$y:V!$xe@U!&6g8!$z-[!'PsJ5`!'9O/!#[MQ!$yu6!z1$f0O2Q5cQ5eQ1JQ2df!&RQ4!#L_<!'Oo%4RQ1OO2!%0M+4R!%%F&4R!y:&XO1f2f6p+01T!'OZ2JQ5iQ<>Q4e!'8v$<>!&oe$!'/m-WQ<>Q<@O4eQ!'$]$<?O2!#\C-!sG$!#[{$!x~,O3S<AO4S<BeQ<BQ!'$N1X!|a&Y!|a~!|aZW!s6+4L!|aP!s_$C!s0+B!s0'!|a+W!|a0CO3Q<A!#_B0XQ<CQ!vU%DeQ<DQ!'&I1Z!'&I$<E!'&I=Z!'&I$<F!'&I$<G!sG6NO2S<H!'&I$<I!sG6UO2S<J!'&I$<K!sG6XO2S<L!'&I$<M!sG6\O2S<N!'&I$<O!sG6_O2S<P!'&I$<Q!sG6bO2S<R!'&I$<S!sG6gO2S<T!'&I$<U!sG6mO2S<V!'&I$<W!sG534O2S<X!#t5'!'p9$O3S<Y!%J}$<ZO2S<[O2S<!uF$]O2S<^O2S<!u4$`O2S<aO2S<b!'&I$BQ6^Q<GQ<b!'&;$<IQ<a!'&;$<KQ<`!'&;$<MQ<_!'&;$<OQ<^!'&;$<QQ<]!'&;$<SQ<\!'&;$<UQ<[fa!s1$WQ<Zf`!s1$YQ!'&F$R!'&FE!yD$!$%1'1Z!}%~!}%ZX!}%,R!}%PX!}%+X!}%+X!}%/X!}%0c!'&@5<F!v<&<cQ!'&84<H!sD-!'%{3<J!sD-!'%s3<L!sD-!'%k3<N!sD-!'%c3<P!sD-!'%[3<R!sD,!'%[4<T!sb-!'%K3<V!sD-!'%>3!{s%!sD%!'%>D<deQ<deQ7;Q<c!yr%7@O3S<eeQ<!z}$!&zY$!&z8$!&yc$!&yG$!&y'$!&xg$!&xJ$!&wf$!&w&7YO1O2S<fQ!&w&'Y!&w&&<!~b$h!s[04UO2S<iQ1JQ4UQ7cO2S<jO2S<k!~3&lO2S<!~z$nO2S<oO2S<!s?$qO2S<rO2S<sO2S<tO2Q!&vh0!%F0761!%Ey&<uQ61p,1Sf9p!&>W:Q7{Q!&nD&!sVA!#g]%JQ<t!s/$!&nA+Q82Q!&in&!sj&2sp!sk%T!%r+85Q!&em&!sWB!tD&MQ<sQ6!&ej/Q88Q!&bt&!sk$!#30'!so%R!%>S9!#rC>;}O3S<v!#rC68J!#lBz4EQ5aQ5!xR$w!yN&2:f3O2f5O2Q1Df7!%=q'!&Zj$4!#ZV$!&Zj14O2f!%h%$f4!&Zj4<x!#CME!#s06<y!#Cb$6!+2n%<z!&Za%<u!#6N,!wE4Mp!&36&WO;!x@6OQ<rQ!&Z\1!&OS&!x=&x!sv+!&V:5!x>?!x0/!#tG+8Z!#s_e!v+$<z!&RS%!uy4x!uy4Q!uy=QQ<qQ!&RN9!uy&z!uy-!&RN3!{9H!s/;!$%D+i!#qX+8jO!#qP8!$%<,!#ub,8`!{z{!{o+!&,7&!{t'!{,[!w|&{Q2?!w|$|!w|/z!w|/Lp!&Nr&!w|9SQ<pQ!&Nj98c!x#'~!sy/O!#5[8eQ!&KU&!s[F!tL&UQ<oQ!#wP'@!#wPM<1!x3/!#v\+8p!#v8~!#v80!&A{'5!&A{%sO!&A{&4f5O2f3!#5#-6O2S<{f8O2Q<{Q1Df;Q!&A{$4!&i[$!#5V'<{f!%t^$f6!&A{K!yQ@!&Ar><z!&Ar%<u!&Ar+61!#EB+!x,%Ip!+`s&Kp!&Az&WO?!xA6YQ<!''[$!&Am+Q8tQ!&>F&!y2&!#3m&!#3a%!yh9vQ!&:6&!s\G!&:6'<!$/5$!&:6+Q8xQ!&6b&!sp&|!sp0L!&0s?2>!s\H!tN%<hQ<l!s/$fQ<g!|_21!&2R&[!&2R&!t#&!s;'!t#%V!t]@!#CC-[O1!skJ!tl&k!%ZR%<iQ<j!t#'|Q8}!xy%!sp$!sf%W!#7D6Q8~Q!&+Q,6!tL+!sZ8!&+Q/!#MW5!%jW'!&+I&[!#MT~!#MTXY!#MT+U!#MTOY!#MT'Y!#MT'Y!#MT-Y!#MT/|!&+I$<}!~X$Q<}!&%[9<|!&+I$<~!sO&~!sO>1O2S=0!sO%=0!sO>2O2S=1!sO&1!sO>3O2S=2!sO&2!sO>4O2S=3!sO&3!sO>5O2S=!&/7%=4!sO>6O2S=!&/7%=5!&+I9<|!&+I$=!&/7%=6!&'x9<|!&+I$=!&/7%=7!sO>DO2S=!&/7%=8!&+IC=9eQ=9eQ9@Q<|Q9OO2S=:eQ=:Q!&$U:!'yl:62!&$F&=!&/;%=;!%}B0=<Q1D!s{U!&$>,=!&/C%==!&#A0=>!t$X!&$>$=?!s{&?!s{2@!s{X!&$>$=!-&s%=A!uz2B!#Q2$=CO2S=DO2Q!%|s$!s~+!%|z<!sI0S=E!t/&E!%}%1=!#Sw$=>Q=!u4$!&$/'[!%~}?!sI/S=F!t'&F!%~}1=>!t'%@Q=CQ!&$&-[!&$&D!t'+G!t'&G!t'3@!t'%BQ!&$&'62!v-=!sB%S=H!su&H!v#3B!&$&=Q9eQ63!%}9&=I!sj&I!%}9B63!%}9/=J!s_&J!%|]B63!%}9&=K!sZ&K!sZG!%}9$=L!sZ&L!%}9;=MeQ=MeQ9lQ4`Q9nO2S=NeQ=NQ1\Q!%et'\Q63Q::O4S=OeQ=O!$:24<2!$9S,:p+01^Q6}Q4]Q6~!$9S/]!$9S%!%a&9!%`u4!%`m'!%`e'!%`]'!%`U'!%`M4!%`E44fQ4i!t6+4fQ4jO1Q!%]G>!$;91!$;3'!$;>,YO9S=PQ<A!$;>7!s@$O4S=QO!$;>:!vU$!%O{,Q!%Ov$6}O2Q::O5!$;W,=Q!$;WG93Q:mQ=PO1S=R!$;W>=RO2!$;W&=S!#`P%!$|l'!,XB5Q!$0:-^Q93Q=P!$tc6_!xY&!,Zh3!#aR$93Q:v!to&T!$/#&93!sX%:y!s@&U!$<&I9mQ!u]0!u@5b!u@B_!sj$!u@8`!u@&_!u@:mQ!u8-m!sP%!u0:!%&,@a!t7&`!t73!$\#$`!$#q&!$w'=_!$w'=1c!$e;8O!$=a7!#F%$b!#F%%:C!#C~$:D!#CO$=V!w7Cd!w7BaQ=V!w7:b!$EY,!w76=V!w7-=V!ss&U!$>R8:lQ=R!$>R,!tw+;7Q:r!tn>b!sa$P!$D-6!$>]&:l!tW-!$C~&!tW2Q;1!%<o-e!#Iq~!#IqXc!s6,!$zn&c!$znSc!#@d'c!#@d'c!#I}-c!#I},Q=R!$@~,!wX,@Q;3!wX>eQ;2!wX/!$D],!$A1'2!wX-!$D]&!wX3!tE3DQ;8!tE>fQ;6!tE0!$DV+!$A<'6!tE/!$DV%!tE0Q;>!$@\$!tE,LQ!%CD2Q!$Co3!tE/!$Co+!$@g'B!tE/!$Co%!tE1!$CU3!sx/!$CU+!$@g'F!sx/!$CU%!sx-Q;K!$@/,1!&<{&m!{<~!{<Zk!{<5k!{<Tk!{<+k!{<+k!{</k!{<0P!$E\6!$C0'N!vy/!$E\%!vy/!s`&!$ED+=!$zd$!%1m%O3S=W!$C$2!sS/!t5&P!$|=-!v%$n!#@Q&!t:3!#6q+20!#6q%!,\;1!$|7%!s=&!$CQ0=WQ;]Q!$z|7!$F#,!$zb%1!sg+012G!$zZ2!$GC,?!%382!$Bk5W!#;a2!$FC'!#;a=!%#\$S=X!$yy:5!#;d@!$Cc/!uV-!tP&1!tP-!$ya-!$yW-!%,c$3S=Y!tP0!$yN'4!$yN5=ZO2S=[O2!$yK'=[Q!$yF62f@Q3<!ym$!$yF,=YQ=Z!$yF/2!$yF3=X!$yF-j!$yF8<!#JK%!$yF,Q!$yA$<!$yA-!sn$!$y;,O!$Fb~!$Fb~!$FbUK!zU3!$D'9!$E1K3>!$E1WW2Lg!s5$Wf0O1n200212G!ua%2!uj$!s'$i2X2b!ui%X!s+$G!#Et@U!#3%%T!#3%0!,Fq6SO!,Fq/4DQ!,FeBT!}wE!'|\$!#FZ:W!#FZBei2Y3Hsw!ua$Yi2Z2Z!#f>$Zi2[2C!v#%!$mT$[i2\2_!{+%\i2]2H!,>}$]!yv?!%%O$^4UIN!yL%^i2_4UPV2!s4$_i2`4UHD!s4%`i2a4UST!tP%ai2b4UST1!s4$bi2c3US!s3%ci2d3US!sN%di2e3KIL!s3$ei2f3Kh!+h5$fi2g3Kw!s3%g!{G+0!{m9i2h3Kw!%&\$h!sSEi3Ki!%wF$i!sSEj3Kh!$LG$j!sSEk3Kp!sS%k!sSEl3Kw!sS%l!}x7!sS'!wN%m3P2!'8Q$mi2n3P2!'_n$n!x0+!t5<o3P2!#5e$o!#3UBi2p3P2!yx%p!tb?!sS%q3P2!%{9$q!sSEr3P2!s3%r!sSEs3P19!s3$s!sSEt3P18!s3$t!uWEu2P!uV%u!t#Ev2P!s~%v!sR=i2w3HL'!wm$w!#3v<!-^X%;Q2uQ!$Z|+uO2dO3Q1<efD!#43@fCO!,a;5CO1O!,Sx,<=Q1<eQ;^Q1<e!&E:0!t-&!#4>4!-ZU$^O!-`$$!t6$!#4B&!#YQ,3!-Yn,39!u8'5Q39!u8%!sF0:!sF-:!sF&!'J/$!#Z5$!#5@-fG!#5=Ex4Lil!{p%xi2y4Lai!s4%yi2z4Ln!s4&zi2{3Lh!$tC${i2|3Lw!s3%|i2}3LI!#;O$}i2~5Lstrm!s5$~i303LHDpB2130i313LPV!s3$1i322LW!s2$2i332LS!s2$3i343Lsp!s3$4i353H1!yJ$35i365Hlook!s5$6i373Hai!s3$7i382HL!s2$8i392HK!s2$9i3:3HRI!s3$:i3;1s!s1$;i3<1m!s1$<i3=4reg!s?%=o").
Qed.

End Walk.
End FXG.
