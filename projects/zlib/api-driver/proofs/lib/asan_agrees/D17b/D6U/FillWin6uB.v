                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Crc6u.
(*         (E16 raw deflate,           ): read_buf at wrap 0 too. The section takes [rb_wrap (ds_wrap ds)] (wrap 0 or 1)
   in place of wrap 1: [rb_ck] (the adler32 path) asks wrap 1 itself, [rb_tail0] is the raw path (+0x60 -> +0xac, no
   checksum store, on to fill_window + 0x200), and [rb_run] splits on the wrap.
           (E14 gzip,           ): and wrap 2. [rb_ck2] +0x60 -> crc32 (`beq wrap, 2` at +0x78 taken, ra := +0xa8),
   [rb_crc] the call (Crc6u.crc32_run6u, from the ROM predicate's DU/Ck window: rom_local6u's last conjunct,             's
            ), [rb_st2] +0xa8 -> fill_window + 0x200 (rb_st's code after its jump), and rb_run's third case. *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWin6uB () := KReplay.lz_vm "#$yoC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U:FillWin6uA2RI!txg!sw&Model5fw_wf!tpX!ux@9ds_w_size!t$s<ds_hash!t'[!vw74CSTL!srj5LREGSC9!ssT2E1!sm'Mem5fp_sp!tb_6Segs6u8s6u_segs!}m>Z02!|325Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!u{d4fp_S!u-@1!tO=add!tOY8DSLayout8dsl_SIZE!u?hW!vf>t!txcp_window!v,=mul!zShPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zvk5fp_IN!t]b5zp_in!#8Ve6ZIface7arr_lenI!~w?!#:ps8cs_input!t#s7ds!xc%!#=qq6wf_wsr!xrhwf!tlwhsr!s}s5wf_ni!wis:cs_next!{,i!u#4a!u#t;cs_avail!u$v8wf_inle!v%xws!#?o72eq!~0i!t>4l!wAs9ds!#<z&!~/xz!u#s>!u#+!#H~k!w+3pl!#63vprev!{Cwwmask!y,x_!t$$!#C%;sub!wDwhs!s|x!xBxhead!xBwh!xBw!#QA'!t'k!u+/9!x$$hif!#?Ws=!#SH'!t+k!#4T2ins!|Nwinser!v,t;!#B^$star!v't7wf_loo!z8xlooka!|>w5wf_sl!s|wm!y,t>ds_match_!x-x5wf_ih!u's8!{2%_h!#7>ww!#36wigh_wate!#I$wt!#G#wtota!#G#v7wf_wrap!u&s7ds!s~%8!s~UPropExec4getrK!#j2C!#kG,!#H4,4True01!#P@YSymEx2Expr2zw!#`C?3!#IZ9x00I!urU6CatSim6msteps00!v]`mks!#3KV!#eK27s6u_rom!#n9;4bool!#e1=3eqb!wNd6sz!yf$!snX9!sn%Tac6reg_inK!uB<list!#qe-!sF81K!v&A2!#WOc3z!x&a!#l3,3FRM!t^Y6MemRel6mapped!sj`9!s7$_ou!uLk2LFC!#lU7notK!#u{B2!#caa8dsl!#]~$!tQ75proj1!t1b;!t1$calars!sqg!#Rt$A!sqb9dsl_prev!sohheadA!#ega;z!vFd!sq'9zsl!#dE%!{Q_4cell!zA<3na!#3f>!sE$1!ym86eq_ind!#6e;7add_0_r!u|b<zsl!#_V+!{F<!#59dA!#7x$32_u64_zeroI!#=_<0I4!um&9micromega:ZM!s1';!v&%!tU$!$%[=!#7d$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#=>=!v>$!t8J5!t8E7!wo<8B!uq&C!z`@CZ!sT$Checker_sound!#F772eq!#?FC1!t:A=!t:0C!{6<4find!#<48iff!#3o;6modulo!#=_i5ub_S8!sso1!ssj8ub_strm!svs!uck6ub_hd2!stnpv!stoinp!yZ<8eqb_spec!#58;7reflect00!{s,5Lists7ListDef6Forall02I!#=EX!#J3$8sidecond00C!snac_denot!#Kib3mkEC!#>^;ap!#LrdNoVals!#Kjdfam!ucdF0'K!x,i5!snY!#Pr,4e!#9K$!t^i1K!$Dv?5Instr;branch_!sX&!u8i!tHU2!tHj;!snj<!#:478!#G$$_r!#Xe^3rdn!#P/C1!$Iz:?!s<26BvBase=bytes_le_to_Z!#J]_<cell_read_at!#F$?3!sD@!#D&F9!#AVH!$??<6of_nat!sF<9mod_small!#BAD3C!yRc2ed!ukF3!sJF7!#KQ75False!#HD7!#KR:2!w$D5Psatz06!sOK4!vh>3Pol!#FsE!sp&2!u>N1!#<sB1!#<'_9scs!#<+h=!t^%_of_rev!#H073a!#6jm3!u#c7pins_ok!#OQ<prod00I!t~i0K!t6A!#N~E4!ywK5!sOK7!tCE5!~|evv!wrc8vb_goals!ws<3nat!$7Dg;Lmatch!$'{%b_range!s~r2wb!txsp!txzp!#mXd3vf1!xodf!xo&!~Tdrg!so$!#L%_6region00K!slg!#7h`7flat_ok!#L$<snd!t0`6sok!t/@fs!#94c8!w]&!xNd;symex!#[,$!#q~jfwC!tec4RVal!yD`9sym!$fI%1!z{asentry!#:wZ!t]5!#Tm`3run!xcd!uH$!t]%!ze<6length!$T_=N00C!$%+?;bv_unsigned!sPA5bv_eq!~7aregs_ok!}rb_reg!#64dchang!#z%Z!sn-sr_pins!uJ`5sr_i!#5%ainv!vyc4s_pc!sh`9mem!#HK^!v-+_log!zNA4BvWf!#im9x0!#e?j9LREGS_via!#VE;tra!xmb6sr_ge!#9hc:!$,g$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Local Abbreviation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc).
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
Local Abbreviation zst_keep_S := (FillWin6uA.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6uA.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6uA.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6uA.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6uA.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6uA.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6uA.CSTL_set_window ds).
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
Local Ltac runx fuel dirs rds pins vbx pvx F1 :=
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

Local Ltac runx_open fuel dirs rds pins vbx pvx F1 :=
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

Lemma ns_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1b0)) : word) m s6u_rom)
              (mkst R (if cs_avail_in (ds_strm s) =? 0 then ((waddr! (AddrU.f_fill_window + 0x364)) : word) else ((waddr! (AddrU.f_fill_window + 0x1c8)) : word)) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw strm /\ getr R 12 = zw (szwrap 32 (cs_avail_in (ds_strm s)))
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_FillWin6uB ()) [] "#,<Wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3ng005NS1Bp,3memp,1Sp,2spp,1pp,2zpp,2dsp,2rap,5regs0p,3ROMf1f0O;g006Xg0080S1C!sQ$O1g009JS1D!s5&f1O3g00:g!s6$f2O2g00<3S1E!t;-2dsf5O4g00=@g00>GS1Fg00?SS1G!u|11!v971!s/11!vK+HO1!s$1S1IO1S1J!s<3KQ!t761Q!sO5LQ!t`91Q1IO!t;4M!sT78!sJ1N!wAB3HFWO<g00@1S1Og00@LS1PQ1N!sT$O2S1QQ1P!s3$g00@hS1R!tD'!u|&S!s6$1!s%1!sB&TO1S1U!s2%VO1O2S1WO2S1X!wn$AEQ1FQ1KQ1LQ1MQ!tzJQ1OQ1Pg00BKS1Yp,1SO2S1Z!s:&iS1[p,1Sg00CFS1\O2Q1WO!y-%DN!t>Zg00ETS1]Q1Yg00F0S1^p,1p!uG%_Q1PQ1[Q!s:'g00G8S1`Q1SQ!zu+O2S1a!tZ&S1b!t]$GU!uu]!tX%H\S1c!tX,d!tX'!s:&Q!tA+!t>$Ib!t>cJiS1e!t>,f!t>'!s:&Q!uk&D!uk-g!tP/Ko!tPcM8S1h!tP,i!tP'h!wB+N>S1j!tC/OF!tCcPMS1k!sI$!tD%lQ1]!tD$!s;'g00QRS1mg00RdS1ng00SBS1og00T[S!t,$!v-$!sd$q!tk/V3!y:,!vW,!s,$g00WJ!u1WS1rO4!u6'!#3#-;!}?%sO1S1tO1S1u!z_1v!sX$!t],!#3c1!s%%t!#3d-wO1S1xO1S1yO2S1z!uJ$XQ!uJ<Q!ti23!sH/O2S1{!s@$D!tQ2!t0$|O1S1}O2S1~!t5$YhS20!t8C!x0&[>S21Q!wO-S2!wF%\YS23!t}IYg00]oS24!sn15O2Q1]Q25Q1RQ!#5c%:O1S26O2S27O2S28!t9$_KS29!t~F[Q22Q!s}%q!s_$`d!s\7f@f>O4g00b:S2:Q1nQ1Cf@O1!xA-3g00bT!sc8Af?O4Q!s^&mQ!zq$cjS2;fAO1O2Q1a!sd$eD!sd8Bf@!sd'g00f[fB!#3s$3g00h:!sY8CfA!t?4iPS2<fC!t?%!u+0jh!sk8DfB!tF-lAfD!}2$m[S2=!zw23O1O2!sr$n8!sr8EfC!t_,DfE!zH03g00oN!s^8FfD!u?310dS2>fF!u?%!sk/12<!sk8GfE!u?,13UfGO1Q2=!{`2!u:+152!sm8HfF!z^016LS2?fH!tW%]Q!s2%Q26!#3t$17j!sm8IfG!sm19AS2@fI!sm%PQ!s2%g01:[S2A!s>%!sv$<7!sv8JfH!}2,1=OS2BfJO1!sY$>l!sY8KfI!{e,AfKO1Q2BfK!zJ'2g01@B!s`8LfJ!u31AXS2CfL!uz+!s2$Q27!u&&C!u&9MfK!sm1DMS2DfM!sm+!s2$!sm,Ef!sm8NfL!sm1G<S2EfN!sm+!s2$!#31,;O1S2FO2S2GO2O2Q!#5%8fOfM!vq'Q21Q1pfO!#9F$Q!#4m8fPfN!tW-Q24Q1pfP!#4a$H!tZ&H!uE&Q!#4F8fQfO!w[,!tC$QO1O1!ss&Q!tO&!{k$Q1o!s:-!v@$HZ!s{8RfP!v@1J0Q1pfR!ti%I!ti&IQ!v-%g01KL!sn8SfQ!sn1LdS2JfS!zs+!s2$Q1SO2O2fPQ!#J03V!se%2:Q1=g01N<S2KfWg01O=S2LQ15!wf$8O1S2Mg01O`S2NO3S2O!td$P<S2Pp,1SO1O3!sn+Q2KfWQ!sd&SQ!sW%QO2Q2PQ2=!tK$!#<E3HO1S2RO1S2S!#<E%2TO2S2UO1S2V!t';G!#If&7O1S2W!s^%X!t@&Y!t@%!#G0$!t?-1!#Jn,!s8/4O1S2ZO1S2[O1S2\!#=y+!t`']O2O1S2^!t]>1Q!tU'_!tU&`!tU&!x+'O1S2a!uGA2!t[&b!sT%c!sp&d!sp&G!#J{,2eO1S2f!t`A!sn&g!sn&h!wQ&6O1S2i!tY@2Z!sa%j!sa&k!tQ&SO1S2l!sa=!va%m!s\&n!u/0!w7%:O1S2o!vx'pO1S2q!sv>!t?$r!sv&s!xH'!vt,g01Q@S2t!t,&!t$,u!wz%vO3!v=<!}+&w!t+&x!t|,!w&&yO3O2!s$1g01Q^S2zQ1>!s%$Og01R8S2{Q1Fg01S;S2|p,2fxfY!t;$<!{X1!z921!s812Q1TO1S2}O1S2~O1S30!zE-3!zV332!u0%33fXg01T<S34O5Q!tO'0g01UGS35!~A%UgS36!#4l%!zi%37Q1!|;$!tv21!tm4!s+'!t^/!t[38!t[&9!un7!t#'!u:5:!s]&;n010!s#$20000fXQ34O5!y0%!#4l30O4S3<!yK00!yK-bO1S3=!t#&>!xE&!#MO&1S3?O3S3@!se<RO1S3A!se&BO2S3CQ2Pg01VDS3DQ26Q37O2!#5Q$6Q15O1S3EQ2:Q35g01WLS3F!wC$XSS3GQ3EQ3>Q!s/&Bg01Y3S3HQ3EO1S3IO3O3S3J!yo$YSS3KO3S3L!tf,2f1O2S3MQ2Kf[f1O2O3!#\P$i201rpB1120!zZ'i211RpB0121O2f0!sk,YQ2O!u|$!#7Y7ZQ!#7K$V!s>5!y4$^!s>5`O2Q!#4{3ZQ!#4X$f!s>5hO2Q!#3x3ZQ!#3]$l!s>5nO2Q!~u4ZQ!~_%!~10ZQ!}n%!}a6!sc0[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[:[!u[7[!u[;Q!#47,Q2{Q1F!~\+]Q33f\Q!~p1Q!~k$Q!~f+[!{v%N!~f%39Q!}=4\!}=-!}$%!|G/!|#$Q!{z&N!{z&3EQ!{$+!zw%_!zw/!zr1!zm7]!wr:^!wr:^!wr:^!wr:^!wr:^!wr:^!wr:^!wr7^!wr<!sa/_!uA:_!uA:_!uA:_!uA:_!uA:_!uA:_!uA7_!uA9!z3>aQ33f`!z3B_!z3%O!z3=`!z3MO!z3<c!z3Qa!wX:b!wX:b!wX:b!wX:b!wX:b!wX:b!wX7b!wX:!s_/c!u#:c!u#:c!u#:c!u#:c!u#:c!u#7c!u#7!yW>eQ33fd!yWBc!yW%P!yW=d!yWMP!yW<g!yWQe!w>:f!w>:f!w>:f!w>:f!w>:f!w>7f!w>8!s]/g!te:g!te:g!te:g!te:g!te7g!te5!x{>iQ33fh!x{Bg!x{%Q!x{=h!x{MQ!x{<k!x{Qi!v|:j!v|:j!v|:j!v|:j!v|7j!v|6!s[/k!tK:k!tK:k!tK:k!tK7k!tK3!xG>mQ33fl!xGBk!xG%R!xG=l!xGMR!xG<o!xGQm!vb:n!vb:n!vb:n!vb7n!vb4!sY/o!t1:o!t1:o!t17o!t11!wk>qQ33fp!wkBo!wk%S!wk=p!wkMS!wk<s!wkQq!vH:r!vH:r!vH7r!vH2!sW/s!so:s!so7s!so/!w7>uQ33ft!w7B!#\7$3T!w7=t!w7MT!w7<w!w7Qu!v-:v!v-7v!v-0!sU/w!sU7w!sU,!v[>yQ33fx!v[Bw!v[%U!v[=x!v[MU!v[<{!v[Qy!ul7z!ul,fxQ!$2bUzfyO;!#]6$Z3S3V!#|:-f{!so%!sj&fzO9!sP%[8S3W!#Y^&!sy,f{O4!sG%\CS3Xf{!#fM+NO2S3YQ1N!vR&X!t&%Q1\!s7,!$+K'Q1a!s</c!s<8!$&,'g!s</!#Z\%Q1j!s<$g01]GS3Zg01^N!v43dsO4S3[!vQ%f{!sm%1=g01_XS3\!w'$A!sD&0O1g01`1S3]Q1@O1S3^O3O1S3_Q!sP'f}f1O1Q!s?%!#Ys&21x!xH$2!w5&{!#lh$!s$1!zn>~Q33f}!znB|!zn%`!zn=}!znM`!zn;p+01A!zqH!y\2}!y\1|!y\$Q!yW8~!#n,$3Xf~Q!yE1~!yE3~!yE8~!yE8~!yE8~!yE4Q3ZQ!y#+~!y#'Q!xS-!u{'!xV1!xQ0~!xQ7g01`S!v4/p+01@!v7'f~g01a[S3ag01b6S3b!sQ>O8!{?%cAS3cQ1F!sE'p!v\&g01dLS3d!sA9eUS3e!sA9f^S3f!sA'!v:+!#3E%1SQ!sR$1O6g01giS3g!sl,2zp!sD'4!uh'f1O3O9g01i2S3h!s},!#p}%YO2S3ig01j4S3jQ!s%7g01jSS3!#Cg%lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3r!#f7+5g01k2Q1nQ3i!s+$!tK'Bf0Q!sO0i231z!zv$3f0p,1Sg01kNS3s!#d-%6!sb,A!u+$!t54o!t%'!vM8!s_$O1Q3aQ!vw+!sP@O6S3tQ!vx+B!vx'!sE'4S3ug01m;S3vQ!x5+B!|j$!sI$4S3w!{-$tQ3uO2S3xQ3vQ!xz+!sP1y!sP$wQ3xO2S3z!sP$c!sP8{!sP$yQ3zO2S3|!sP$!za4B!~E+!s]$8!sZ${Q3|O2!ux$V!sW=!v$$!s\$!~y<!sW$!~|'!vg%!#3#/!sw+!#3&,!sM%!#3,5!s?&c!s?;!#334p!x%0!#366!to%!#399D!#39?!sa%!#3<5p+01@O3!s$-7!{5-!$=&-Q2MO2S3}Q3n!#8c$!vm%1!zg&mV!s<,B!|^%~Q2Ng01niS40!|5$Hg01oES41O1g0201S42Q!s3'QS43Q1nf1O2g020oS44Q1n!sB$1MS45g0221S46!s;'2\S47g023;S48Q48g023[S49g024;S4:Q!sQ&Q47Q!sG$Q!sB%_S4;!sB:5CS4<Q1ng025nS4=Q1n!#3L$4>g026QS4?g0278S4@!sA$3O2S4AO4g027[S4BO7S4CQ!t,9Q!t$$Q4Ag028;S4Dg028bS4E!s<$!t9%SO2S4FQ10Q1:O1O3O4Q!s{%GO7S4HQ3]Q48O1Q4HO8S4Ig029E!t:,9O2S4Jg029gf0f2g02:YS4KQ35g02;3S4LO2S4MQ!#r|%2;Sf0f2O2Q4LO3dg02<?!ug%f!tI$S4Ni244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127!sr$!$+D%f0O2S4OQ1]f0!$-j&!sB+1O2S4PQ1]f!$1M$S4QO2S4R!{'-7f0!ys,DO1O1fbO2i287__arith!tO$8i29;liafast_de!ts%9!ye$<^S4S!|:$ng02=7S4T!#?s&~O2Q2GO2Q1Y!#Ft%nQ3~!s4$!sa$=W!#3J0,3HU!$:\'Q4T!~o$2M!sg&g02>d!sW91]Q!$LU&g02@1!sL>!#8Q+2g02AA!tPA!}X1!tU'BQ!s\C!#41'S!s\,C_!s\Cc!s\6Dm!uC:lg02F;!x&,J!~w$4!#Le$g02F]S4V!t''!s<$3Q36!s1&2O2!#EW'p+01KO1O1!#EW%5Q!s^+!sF+L!sF'!#N\=p+01QQ33p+01PQ34O5S4W!#Fu2f!#F`7!sY,!#FcF!td+O!ui%X!#Fr>S!#Fr:S4Y!#Fu,1!uh3M!uh+S4Zg02G@S4[g02GaS4\g02HiS4]!#7r%Og02IoS4^!u>$g02K3S4_!{T$GQ1n!#?c$G!t,$U!s/&!#:u'!s5&c!s51e!s51h!s51!$Mj&!s6'!$8I'!s6&D!s61!uJ+N!vN%`Q3HQ1nO1!#::/!s$&g02KPS4a!s0$LWS4bQ2;!sc&Q2>!s0+<!s0'1o!t+/O4g02M\S4cO4S4dO3S4eg02N`S4fg02OhS4gQ!#D`9!s%UrO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!s]$sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51Q1YQ3rQ!uG5!sF%2O1S53O1S54O1S55O1S56O1S57O4S58Q3GQ!y`$Q0S59Q3Kg02R8S5:Q57g02RjS5;Q1YO1O4S5<!sT%Q!sO'T2g02TdS5=Q2eQ57O2S5>Q!sW-?!sW&4fQ57Q2MQ3n!tw3!t[%@O1S5AO1S5BO1S5CO1S5DO4S5E!tA,4LQ5:Q5=Q2Fg02UlQ26Q5DO2S5FO2S5G!tG/HQ3HQ4\O1O3S5IO3S5JO3S5KO3S5Lg02W4S5M!{{'1nQ2zQ42!#TC$5NQ5N!~Q'?Q5NO1S5Og02WRS5P!|z&QQ2P!#Bm$r!z&$XRQ5Nf0O2S5Q!#9[&g02Y4S5Rf0O1!#8>+3O2i2:2bs!~S$:!~[&3g02Z1S5S!~&'p!#JI1!s/+f=Q!u0$!s@-n!#3<%!sI+0O3!s|%Q2NQ!#Bx$!s%%3HQ41O1Q!#Bt+[;S5T!t{%[YS5U!}H$f1Q!s;$!s+6!#CI$3O2S5Vf3Q!sW&O4!s23!sY%!su&3!s]&2O2S5WO4!sU1O4S5XQ!#D;%Q45!#CB9\7S5Y!#BW8!#Bn?!#CP$1Q19!#<\%\[S5ZQ4>!#B[&5[!shG2~O2S5\Q!sa1]O7S5^!#C>+!#DH@!sc$A!sc+_O8Q4JQ4N!#B]$!#BQ$!#BH$!#B@$i2;4__x!y9%;i2<4__x!xI%<!xC,!#A-&f!#=D$S5`!s6&!#9/%5aO2S5b!s;'f!{z$c!#B[-!s+$;!s+$<f0Q!#Aq'!#7Y'!$KU$5d!#B$%S5eQ5d!zQ-O!u3%8!#Bo$!#@@/!$MW%`Q2Mg02]BS5fQ3r!#Ko$S5g!wX$]bS5h!sY,5g!zvBQ!yFDQ!w[/!sH9!#J_8Q!#IVAg02^ES5i!x?&!#IN%!$>},2}O!$>n&5jO2O3Q4?Q!#I{%!#Ip$V!#4D$k!xv+lO7!t{,!tdX!tY$D!t5-<O3S5m!t0&O7O8!z%C!yy%!yq35bQ1OQ4P!$Pi$f1Q5!$f/&S5n!#IY-!x;$oQ1]f!y8%O2!yv+!y|;!yZ3p+01FO5!y_/O3O6O8Q3iQ!#YE,2zQ!#7I-5OQ!#7<'P!$H@$g02^hS5pQ!#AA$QQ!#A<~!#A<Q4X!#A,>Q4aO3Q!#@{'O!#@{'O!#@{'O!#@{-!$VY$4Q4cO4S5qQ51!#I%$2!#:8%Q!#:++Q!#:#%5pQ5q!#=B%rO3!#9v%:O2eQ!#Dx+Q4dQ58O4eS5sQ4[Q4\Q4eQ5<Q5K!}Q%p-!}T`!{2A>!{2$!#5~+t!~%C!~K]!tVC?Q5\!tV+ug02_lS5v!s[7f5O6S5w!~%,g02`PS5x!tGVA!#9\1yO6S5zO8!}}Qi2=4__p!#T\$=!wx01]!#Tb%!#93+3!#8{%{Q5`!~8/3O2S5|f5O2Q5{g02a4S5}!~5%S5~!~D2!~J8!s+$=f0Q1]Q5d!#UX$6!~^4:f=fnO7!#9>/!#^<%nQ5p!zP$7O2!s1'!#Cq%2S61O3O1!z{4<O4eS62!z{-?Q5Jf7!sw1>O2Q61O3!se4?!se$3!se-EQ5IQ!#B~+Q!#^e$4`Q4`f<!#Bq%4`Q!#Bk'4X!#Be9!|<4!#Aa/!#BX<5Wf2!#BB,!s2FO4S64!#;oC!#B285[Q5yO7S65!|i+!#@>D!z<%!u^&4SQ5a!ys&0!ys$O2S66Q!#?a6!#8]&f=O3!#?024`!#?&-Q5fQ3n!#>}%6!y#$hQ4`Q67!w'@!u~E!u_-4I!u_P66Q4RQ1OQ!#;G'7!#;G>!ub,fn!#An0!#;5%!#;#DQ5rQ2M!#84$n!#84>DO2!#81?E!{M$8!{M-!#MO'!#8623GQ41g02aQS69g02b=S6!#LT%bfS6;!s1%cOQ1nQ2t!$oy%S6<g02d0S6=!sj$lO2S6>O3Q!s6&kO2S6?O3g02dYS6@O2S6A!t9%Q6A!x4'!#;`$!|=1!|C02!s6EWO4O4O4f1!|,,S6B!#:F`!#Jx$2Q1U!ub%C!#7]06D!#:VC!}2:yQ6DO7S6E!#:u|6C!tu&Q!#:m94O6S6FO7S6G!~`,y!#9zQ!#9l,5a!~p&5`O2S6H!|?$|f4O2S6IQ5{!#9@E=f0Q60Q5dQ5ef2!|N$6S6J!#37/!#8,/G!#8,%S6K!{a4HO4eg02eE!{`%O2S6LO6!s$'g02efS6M!sY/!#W/%8Q5LO3O4S6NeQ6Ng02fmS6O!sm$!t1'PQ5qO3S6P!s['H!s/'!#Wv'!#Xi&!#YK+8!#WZ+!s$%S6QO3S6Rf0O4Q!tZ+PQ5qQ6RO4S6SeQ6Sg02h;S6T!uq$=!#bN%RQ2OO2S6U!$_/9!sJ&QO2S6VQ2VO3S6W!sG6YO2S6XQ2^O3S6Y!sG6!x;$ZQ2aO3S6[!sG6dO2S6\Q2fO3S6]!sG6hO2S6^Q2iO3S6_!sG6kO2S6`Q2lO3S6a!sG6nO2S6bQ2!w9$c!sG6sO2S6dQ2vO3S6e!sG6xO2S6fQ2yO3S6gQ40O2S6!tg$iO2S6jO2S6!tU$lO2S6mO2S6!tC$oO2fgQ6TQ6WQ6ofc!s1$YQ6nf_!s1$[Q6mf[!s1$]Q6lfW!s1$_Q6kfS!s1$aQ6jfO!s1$cQ6ifK!s1$eQ6hfG!s1$gQ40fFQ2N!#4n$!s$1!u@,!xW$Q!#La'R!#La~!#LaR5d!#LaMP!#La'P!#La'P!#La-P!#La-6pQ51!$iU&!v&+V!v&&6pQ4gQ52O1S6q!sL4X!sL+g02hVS6rQ51Q5;Q2]!#7u$s!sY4Z!t#1AO1S6t!sL4\!sL,5;Q2eO1S6u!sL4^!sL16O1S6v!sL4`!sL01SO1S6w!sL4b!sr1pO1S6x!sL4d!sL,6rQ6t!sR$u!ub%y!sT4f!tH1!$so'6z!sQ&40!$#R4O2S6{eQ6{eg02i^Q6!wy$RQ3Gg02jfS6|!#>e$kFS6}O2S6~g02lNS70Q1nQ6}Q2MQ51O4Q3GQ6~Q!s=+1SQ6q!s=52XQ6s!s=6_Q6t!s=6cQ6u!s=6gQ6v!s=6jQ6w!s=6mQ6x!s=6rQ6y!s=6wQ6zO4Q3HQ6~!{f9S71O3S72eS73Q72Q6TQ1OQ1ZQ1]p!$~R0!s%~!s%O|O1!s$AS74!sIC!s$AS75O1S76O2S77O2S78!v1$!%/H'UO2S79Q1]Q2UQ!sM%:O2S7;!sM0!%I0,7<Q1]!#5J+!sY%=O2S7>!sY'd!sH$c!sH0?O2S7@!sH'f!sH$e!sH0AO2S7B!sH'i!sH$h!sH0CO2S7D!sH'!%D~$!#6>'!sI%EO2S7F!u21!%&g'2S7G!s[$!%0#+!%$0$!$J>$7HO2S7IO2S7J!sh1D!sh-K!sh$D!sh2x!sh%LO2S7MO2S7N!w,1!#f{&Q!sN%OO2S7PQ1]Q7OQ1GQ74O1S7QO2S7RO2S7S!#;}$7TO2S7!wi$VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\!{Q$ZQ77!#\Ag!#fo^5wO7S7]!sg,C!#Y`P!#Fj$S7^!u:0!#dk&f4O2S7_Q5o!#XvFS7`f0!#eF$!~^8!%$m&!%1r57!%Q-'7b!#l35S!sK%c!#l3&7dQ7cp,1Sf@p+01MO6!#Gp0!w[~!w[D5w!#L3@!#kG17a!#k0&!#ju'O7S7e!#qOK4D!sp'!}I$f!#O&&7g!xxW!xu5f4!#ja'!wl+O2S7h!#V0$!tD%i!#_-JZQ!x&AO4S7jQ6TQ7;Q7[!s/$9Q7:!|v~!|vG!wI@!#pV$NO2Q4?!#fz+Q!#e#-!#R5Eg02ln!y002TO2O3S7!y,+!x=h!x;$Nf1O2f4O2!#6/&=f2!t>$S7l!#ofB!x:,X!x:'2sp!x;%N!}?~!}?t4A!}+2!wtI7kQ4DQ!|v+!|snf1!|k&Q1]Q7l!|i$!wRKQ!wRCO4S7m!|^$>Q7Z!s/$<Q7=!wi~!wiGt!|52C!{Kk]!$B\%!{K$!#:]Hf0Q1b!ve%!#BO'!vi%L!vi1S7n!vU+!s%%!tM,!#bM&Q69Q!#bC&mQ!s-%n!$-i$SO2Q!#b$$!s6$!#b-%jQ3kO1O2Q6?O3S7oO3Q6@O2S7p!sw&7p!#b3-S7q!#b68!#k7&4!#jw,!s2/!$/FB4O2S7r!sY/S7s!st3!#c%/4Q5VO4S7t!t81O4S7u!yPD]!#bGC!yr\u!#aV:6O6O7S7v!#8\}uO2S7wQ4?!#eA&8O2S7x!#c?A7O6S7y!{v/!uhQ!s|98O6S7z!#?{Hg02ncS7{!s4$FQ7x!#X6$!#5}8!#?H$O8O8S7|!#x,P>4__x4!s4$>!}{%i2?4__p!#l_$?i2@4__p!#t3$@S7}!|y95`!#xT+4!#xT$7~Q5{O2S80!#J-'f4O2f6O2S81!s:'u!s:$8O2Q1Of:!#@o%4!%m2$f5!#7&$!#71&f5!#70,S82!#fm4S83!#3a?>!#3g$!s+$?!s+$@S84f0Q1_Q1zQ1]Q7c!#yS$85!#4/&!#MK+!#49&5f@fqp+01G!#4B$<S8!#801Q6TQ7@Q7YQ6TQ1dQ7?!$3T~!$3T'!{v@F!#AL0!#88ZS87Q!#82/PQ!$Jx$!#8'CS88f0!vt'c!#7}',3PV2!$1&0S8!#@@%Q7}Q!wf%dQ1zQ!w[7c!w[8KO<S8:!w[6BQ7X!w[$fQ7A!t3&87Q!ti/e!ti-HD!ti4;!#9i>!#8[4!#}&=7s!#|d/4Q!#7`58<!#7`~!#7`&!#7%~!#a,&2S8=!#7-+2WO2S8!#u>&Q!#6k]!#6PJQ!#6K'8>!#6KI8?!#A:S!#6C%!#6;$!#63$!#60;80Q!#5_+!vD%!#5d'!#548@!#54Rf0Q1fQ1~!|I-!#Za+e!|I3Fp+01JO<S8A!|I6DQ7W!|I$iQ7C!}V'^Q!#Vj+!$At,!$=9'8B!tF'h!#CO-I!#Kf~!#KfU5lO7S8C!xs2!#Jmg5nO2S8DQ!#TILi!vQGO4S8E!w^$FQ7V!w^$lQ7Ef7!#4M>!vy&!#G>/!#Fv&!tu$F!s:1mO2S8G!s:'>Q7o!#q#%6@O2S8!#z0$1Q8H!$&ED!$&'17rO4f6!#G5M6O2!sV0!s22!t,06!sZ&5O2O4!sF/V!s]/!#6^$I!#G@~!#G@D7z!#5OE!#55E!#6S$ZO2S8J!s4'RO2S8K!$It%!#F|$7O2S8L!#>B3!#8Bm>Q4?Q8K!#H/A9O6!unb!t7&J!uBa!tm::O6!#9KI8LO3Q4D!#9@A!#9D$M!#9DTi2A4__x5!s4$Ai2B4__x!sT%B!#9`J!s%%7~!#Hp+6Q!$nE+f5!$;^%!#Ht+6!#H`&PQ1[f5!s6$4!sG/!y\$Nf;O2Q8NQ1Of>Q1]Q1[f6f7!#I#/7!#Y16!s+8S8O!#:zEA!s+$B!#;-8lQ28!#;-+25Q22Q1q!#p9+!#;-+Cp+01Dp+01Ep+01HO@S8P!#;85JQ7U!s/$GQ7I!#d$~!#d$a!#R?%!#cx9C!#c6mu!#ZiUz!#I'2!#:n$G!#c%~!#c%x!#FO%yO2!#c1Q!#m4/H!se,!#c9py!},'2!t3$!wfKv!wfH!{y&NQ7T!s/$KQ7M!{y~!{yc!#K2%!{y~!{y'!#I/%!{~U~!#H`2!w>%F!{~~!{~~nQ1}!{~aL!{~{}!{~-L!{~M{!wfH!{~&SQ40!s/$PQ7R!wz33!$Op_!{{QCQ6F!{Q]!ve-66!$#a%3!{<E=f0!#<h'f@fq!#Y&0!v,~!v,C6FQ4G!zLXQ!zLY!v_3f3Q4Q!z<+Q!z<B=!#SQ%YQ7cO2!vn;O4!$Bj'S8Q!$Bm4!#C-&g02oFS8R!$Bo%S!$Bo~!$BoR7OQ!$BoLQ!$Bo'Q!$Bo'Q!$Bo-!&>H$!$Bo%8SQ50O2S8T!#wg$8TQ76O!%7t&!$3a&8RQ8SQ52O2S8U!sO&U!sO>3O2S8V!sO&V!sO>4O2S8W!sO&W!sO>5O2S8X!sO&X!sO>6O2S8Y!sO&Y!sO>@O2S8Z!sO&Z!sO>AO2S8[!sO&[!#?y$!sO8BO2S8\!sO&\!#7J$!sO8CO2S8]!sO&]!|M%2!$B~:8^eQ8^eg030JQ8!zF$6|g031SS8_Q1nO2S8`Q70Q!s4$Q50Q76O4S8aQ3GQ!s@02!s@&b!s@43!s@&c!s@44!s@&d!s@45!s@&e!s@46!s@&f!s@4@!s@&g!s@4AQ7HO4S8h!s@4BQ7LO4S8i!s@4CQ7QO4S8jQ3HQ8`O1S8k!|/7S8lO2S8meQ8mQ6T!|p$!wX'!|E+S!|E+S!|E+S!|E/!$74$8nQ3kf0O6S8o!x/&oQ1GQ1sO1S8pO!$a~$122S8q!t4$!t:O8!#|@'!t0%r!t0&r!#=,%!t$'s!t$Xl!s{%t!s{&t!s{2u!s{Xm!s{%v!s{&vQ!uz1w!$?J$8xO2S8yO2Q1ng0322S8z!t',f0!$cx%2!tN/g033JS8{!sN1S8|!t9&|!t90eQ8qeQ6TQ8sQ8y!t5%4\S8}!u0,!t5<64S8~!sN1S90!t5%90!vE0eQ8s!t5%uQ8xQ1nQ8}!v0,!t09Q8~!sI1S9!&Q%%91!t'3u!t'%w!#uU%8zQ8n!s|;{!sB&S9!$0K%92!v13we!$W/,!xN2g037FS93!#;7%U!#;7~!#;7Sc!#;7M!z]=!#;'&94!}k%3S9!&aJ%95!vI0!{a393Q94!}B-3S96!s_&6!wy0!s_:l!sZ%7!sZ&7!sZGm!sZ%8!sZ&8!to1!#8k+S99eQ99eg038K!x'&TQ!%C~~!%C~ZRO1O1!x7NR!x7+R!x7+R!#7%-R!#@H,Q!#8\13kQ8p!s=6!x2%Q1}!sB6l!s=9m!sp%!#9C,2S9:eS9;Q9:Q6Tg039TS9<!$f^%TQ94Q70g03:\S9=Q35g03;bS9>Q!%C3$2MO3S9?Q3KO4S9@O4S9AQ1OQ!sh3Q!sc$Q9>!%Ar&AO3S9B!s^&CO4S9D!xw$Q!%@Y/1OQ4!yb%!$KG$2M!$JO&9E!#3@%3Q!$Ny$9E!#t91!$K>7!&xd$9F!sm+GQ9Fp,1SfBp+01O!#Sz~!#Sz;!$J:J!$K/12MO2O3S9HQ4?Q!%5w+!#S:e7h!w:%f2!%_,$9!&^W$!#S7JZQ!vuAO4!%5]1!#36'1[Q5pQ94Q51O2S9J!%S_&!t\$Q9J!xo,O2eg03<hS9KQ94Q9?O2eQ35p-0g03=mS9L!z1'@O3g03>JS9M!zR-g03?NS9N!sL-S9OO4Q!sv&OO2!%SW,101eQ9AeQ6TQ!zg$!z3$!u%$3}!tn+!#3c+A!%ZE&!yW~!yW/]!#R7I>Q4?Q9H!yAo_!#89&I!y7L8B!y7%!#zw+!y<$K!}3~!}3=!#~',!}3O3A!$U<'!}0o8D!}0+!y[+!},Ki!vtG!&i4,!||-7O2S9P!#3X$!||+P!tQ,O2e!|#'B!|w+Q!|r,CO3Q!|m0Q!|h,CO3S9Q!|h,Q!|h6D!#CS&g03?k!sn/3GQ6|!sq%O2S9RQ9@Q3GQ9RQ9CQ3HQ9R!$Ge%9SO4S9TeS9UQ9Tg03A4S9Vp,2fxQ1Fg03B@S9WQ4iQ3GQ35Q3K!s/34LQ3HQ35!#=g&S9XQ3GQ1?Q6}O1g03CKS9YQ57!#>M%!s>%Q9YQ5D!#>K%!s9%!t`'ZQ71Q8lQ9Sp+01VQ!#@Q~!#@QTT!#@QBS9[Q4a!#@R+T!#@R'T!#@R'T!#@R-!sx$O4S9\Q4cQ32!%c@%UQ34g03DPS9]Q5;Q38O1S9^Q3GQ6}Q4g!#@T$!s4,!$MO%!s9'6q!sB-m!sP0n!s40o!s40p!s40q!s4+5!s=-4h!s=,7!s=-j!s=,F!s=-l!sy/4!tY04!tY04!tY04!tY,6s!s/'t!s/'u!s/'v!s/'w!s/'x!s/'y!s/'z!s|-y!t20z!s40{!s40|!s40}!s40~O!xr$!zu$3!s$aS9_Q3Hg03EYS9`O1Q3jQ5CO1S9!#ZN&!#ZW'!#ZF'!#Z5'!#Y|'!#Yk'!#YZ'!#YI'!#Y8'!#Y#'8jQ!#GR4!$ht$75!#Cq$b!#G_<!sB8l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=84h!s=9i!s=9j!s=9k!s=9!us94!us94!us94!us94!us94!us94!us:s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=%!#a@8!s$cS9!}A$9=Q9?!s/'BQ3HQ9=!#:n&dQ3H!#<|%9=O2O1S9e!sH'Q3GQ6|!s%'}!#f;$9fQ8_O2S9gQ6}O2S9hQ70Q!s4$!s/$fQ8_Q70!sV%!#P$$O4!%D5%D!uw%!sYB1Q1YO4!%Uv%7O4!t]$h!u#'iO9S9jQ6RQ4K!#h$$F_S9kQ42!%::$2S9l!s|$!s9+Q!sU$O4S9mO2Q2:Q9lg03GhS9nQ1FQ!#?#$4LQ9XQ9Zg03HiQ32!#=}$g03J5Q1nQ9[O2Q9SO5S9oQ3!%;M%8Q9mO3dQ4Mg03JUS9pQ16!%jl$6f1O1Q!%-l%6f2O1f1f0!%k@+3K3S9qf3f2O2Q!s/$1!#O_$r!#DB$!sN%Q9q!&tc$!s/%0O2!sh&6f3O1!sA$!$Wz%S9sQ9r!sB&4O1!t$$!sB&g03K]f2!tO%f0n20!#C1&12!s-%0i2C2b!#T&$Ci2D2b!%TC$Di2E1n!s1$ES9tQ!uW49spB112C!s+$D!s+$ES9uf0Q1<Q33Q2PQ3!yj$vQ4KQ1nQ32!wI%!uR$!sK%!uT$Q1<Q9vO2O3dO4i2F1HpB212FS9wf4f3!u4&L!%|E-g03LAS9x!#\B%W!#\B~!#\BR9F!#\6MU!#Bb'U!#Bb'U!#Bb-U!#uX-9yg03MFS9zQ9jO1S9{!yn$1OQ!&{~&Q!&{y$3NJS9|g03ORQ71g03PZO2S9}Q9{O2O2Q3KO3S9~!%6N%!%~H'Y!zH&:!#Kd-0!w6%Q]S:1!#I@%VQ9yQ9jO4!&$m4W!#DS%V!&$m$:2!&$m,!%7[$!u;$RaS:3!u;%:4O2O1g03ScS:5Q9y!se$g03TjS:6!sJ&7O3!&%3%!#b8$!zV$1!&J81!x~+X!#bB~!#bB[V!#bBQV!y2+V!y2+V!y2/V!y2/:8Q!x}0!xL5Z!xL'9!xL2Q!xG+WQ:8!xG:X!xG&W!xG&:!xG4:8Q!x:%Q:5Q:8!sv&!x$9!&/J@Y!t:&!'-:$S:;!&/J-9!s@,!&/1OW!vL$!&/-=[!&/-;:<O!&N}-!z+2Z!z+~!z+]X!z+RX!z++X!z++X!z+/X!z+0=!z+C\!z+'>!z+<YQ:=!z+:Z!xp&Y!xp&?!z+5=!z+/=!sv&!z+3!wo0[!wo~!wo]Y!woRY!wo+Y!wo+Y!wo/Y!wo0@Q9{f1!wo52K!#?_$!wu&]!wu'A!wu<ZQ:@!wu:[!wu&Z!wu&B!wu+1!wu'@!wu/@!sv&!wu1!~sA]!t2&!'/p$S:C!~s4\!~sU!'1/$:D!~v?!'0D;S:E!~v0!z#+]!z#~!z#T:D!ysN[!ys+[!ys+[!ys/[!ys0FQ9{f3!ys86!ys-`!ys'G!ys<]!vY&^!}Z~!}Z]\!}ZR\!ve+\!ve+\!ve/\!ve0H!|e:^!{Y&]!{Y&I!{Y+4!|e'H!|e/H!sS%!|e3!wc57!wc-a!wc'J!wc<^!wc&_!wc~!wc]]!wcR]!wc+]!wc+]!wc/]!wc0K!wc:_!wc&^!wc&L!wc+5!wc'K!wc/!w3$^!wc1!#5H@a!t0&!'7,$S:M!#5H3`!#5HT_!#A=Bcf1O2S:N!#5H8O!#5H/!ym29!ym$:NO3S:P!yd<a!yd&b!yd~!yd]`!ydR`!yd+`!yd+`!yd/`!yd0Q!yd:b!xZ&a!xZ&R!xZ+8!yd'Q!yd/Q!sS%!yd1!w+/b!w+&c!w+~!w+]a!w+Ra!w++a!w++a!w+/a!w+0S!w+:c!w+&b!w+&T!w++9!w+'S!w+/S!sS%!w+-!}hAe!t-&!';>$S:U!}h4d!}hU!'<U$:V!}k?!';j;S:W!}h0!y6+d!y6&e!#@:~!#@:SV!y&Nc!y&+c!y&+c!y&/c!y&0X!y&:f!wz&e!wz&Y!wz+<!y&&!vG%f!|W~!|W]d!|WRd!vS+d!vS+d!vS/d!vS0Z!{t/Z!vE%!{t0!vl3g!vl&f!vl&[!vl+=!{A$8O1S:\!sH,O3S:]f0!z`$2!su&!s[3!wI+g!wI~!wI]e!wIRe!wI+e!wI+e!wI/e!wI0^Q9^!wI+!zH&3HQ9`O1O3S:_!wQ<h!wQ&g!wQ&`!vt+>Q!wI%!s@%!#3=&ef0O1Q:]Q9tQ!#fF'9Q:\!#f>&8!#f>29!#f>':\!#f>%!#f9$!#>Q&L!sM$8Q2Ng03UmS:a!s7%O2dO3S:bQ:\O3Q5MQ1=Q:\!sY$!u<3j!u<&i!u<&c!u<+@f0!s?,O3i2G1b!y^$GS:df1Q39f0O6!sx5i!sx&!'Ef$S:e!sx+?!#7K%!'F$&g03VPS:f!#8@=k!ss&j!ss&g!#8@3j!#8@Ti!#8@$hO2O1S:i!#8C:m!#8C<j!#8C&f@Q6T!|f'!vZ-!tk&i!tk-!'f\3@O4S:k!tz,2Kf@Q3>O2Q3?!%w6-!s>%BO2!uA6h!uA%l!#:[52KfB!#KN,l!uD9S:mO2S:nf0Q6TQ:kQ:mg03Vj!tz1!w/$f@Q3Jp+01df8Q4MO9g03X;S:o!ts+!'h&$3=Q2NQ:a!s2%!zJ&pQ3EeS:qO2S:r!#3|/j!#;h~!#;hSl!#3pMh!#3p'h!#3p'h!#3p-h!#3p,g03XYS:sQ9_Q:q!y_$1Q3?f<Q:qO1!~b$=Q3?O2O6!x/&:r!xw%!w#+A!w#'A!w#-A!w#&t!w#%uO2S:v!w#0k!w#~!w#Uh!w#Ni!w#+i!w#+i!w#/i!w#-Q!vz&u!vz&:if=Q:u!vz+:i!vz/vQ!~W$!&5R,fB!}3:B!}3;j!#OR+S:w!}33D!}3-n!}35S:xO2f1!}+$wQ:x!#OU$3Lf<f1g03Y]f1Q3JQ3JQ4Mf0O5O2i2H2HrpB012H!s+$0O4O4i2I3A12pB212Ii2J3A10!s3$JO4S:y!sI%K3Hms!s<$K!#98$i2L4__rc!s4$L!st$Ki2M4Hinv!s4$!+Mt$2n211100001012!s/$0!#?3$Fi2N3Hf!t]%N!sSEO2H!'qj$O!sRC!#6W%!sL&0!sL-122000i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!vE%Ui2V3Hs!v$%V!#KF5!&xQ09p!&x8-!&w$-ei2W2E!u;%Wf0O1Q3\Q4ZO1!&GI,!&pB%!&=P,!&=b'!&nl,3KQ5:Q!&nT/:z!$%Q'3S:{O3S:|O3S:}O3S:~Q!&Ya1:}Q!&Qv1:|Q!&QI1:{Q!&I4-!t/,!$y,3!%EM08GQ6;Q1nQ6<Q6?!}k$6@O2S;0!sP&;0Q!%E+6!&GXD!&X>96DO6!$JtB!&FmD!&Ea-!&X]R!&Ea0!&Wi&Q6HQ6IQ!&WoG=Q!&EB13\Q6K!&Vz4:zO4eQ!&D|-Q!&Dw9:~O3O4S;1eQ;1Q!&Dr$!&Db':zQ6QO3S;2!&D-5;2O4S;3eQ;3Q!&3>'78Q7\Q!%y0-!%oS7!%l#F7pQ7q!xg-!%i;E!xg95]O6S;4!w~+!%dRP!s+$!%U,5S;5!%U0;!&]4';6Q!%bqU;7Q!%b0E!%^c';5Q;7Q!%^,E!%]R@!%oD+!s/1!%P72oO2!}p,8F!}p+!}d/!w}-!%]XD!wa-!%Yh~;6Q!%Y7TQ!%XY<!%T,`!%SC/!w-8q!w-/!s:&pO2!w6DI!w6OM!w6ZA!s+$!%KJT!#5K'!%If`Q!%H~3!%/o3!%$3%Q!$|S%!$jH$9UQ9TQ!$V^+Q!$VY@3KQ!$VY0;8Q!$Uu3!$Su$!$SC5Q!$S>%:O1S;9Q9_!#Uf&Q9aQ9cQ9dQ!$Bg,9iO9S;:Q;2Q4KQ!$@o3!s@$O4S;;!$@o&Q!$@j1!tj%!$@J/;;!$@J$Q!$<Q<Q9xQ9yQ9zQ;!tv$<!$9a7Q9|Q9}Q;<O!$9M';=Q!$963Q!$910;:!#`W'!$8o7Q:3!tD&>!#Y0&!$8e%Q:6!s@&?!$8`I:8Q!u20;=Q!$5WB!tm/!$5=7!te,!$5=&!t]:!#Ct5!$4{0!$11$!#Ct&!$3n::=!u:5!$0eA!u:/!$0K7!u:-!$0K%!u:4!tL'@Q;<!$,Y,;=Q!$,<B!tL/!$+z7!tL-!$+z%!tL2!vX7C!vX4!$+`'!$'P4:FQ;<!$$j,;=Q!$$M?:H!u+0!#}A7!u+-!#}A%!u+3!t:,!#||>:K!t:0!#yp7!t:-!#yp%!t:0!v>7M!v>4!#yV'!#xF4;=Q!#x2?:Q!tr0!#t~7!tr-!#t~%!tr1!#t~0:S!sx0!#qr7!sx-!#qr%!sx-!uj7U!uj4!#qX'!#pH<:X!tX0!#mH4:Z!tX/!#jV%!tX0!s`%!#j<2:O1S;!{7$!#j<';A!#j<D:^Q;9!t=%!#g51!#fs/!t$%!#fs6;A!#fs/;Q;@!#fs&:!#fs2;!#fs';@!#fs=:!#[I&<!sj$dO3S;BQ;@!#fn';@Q!#e}$;!#e},!#ec0!#][$!wV+!#e^3!#eD0!sT$!#eD'!#d1F!#Zb$!sX+nf0Q!#W7$!uG$!#W0%!s+$!#W$%!s+$M!#UwGN!sLH!#Vkc!tl$!#@B$Q!s+$R!s+$S!s+$T!s+$U!s+$!#V8D!v+$!#V8:X2N!t`%Xf0O1n10212G12001021112P1112E!t8$G!s+$0i2Y4UIN!tj%Yi2Z4UPV!#[M$Zi2[4UHD!s4%[i2\4UST!#BR$\i2]4UST1!s4$]i2^3US!s3%^i2_3US!sN%_i2`3Hsw!s3$`i2a2Z!s?%ai2b2C!v7%!#YU$bi2c2_!#]%$ci2d2H!'hc$d!wC?!#\s$e3P2!%jC$ei2f3P2!&4A$f!s`+0!w}9i2g3P2!&4L$g!#\kDh3P2!w4%h!xY7!sS1i3P2!$YZ$i!sSEj3P2!s3%j!sSEk3P19!s3$k!sSEl3P18!s3$l!uWEm2P!uV%m!t#En2P!s~%n!sR=i2o3HL'!wm$oi2p5Vwr!'`#%pi2q3Vti!s3$qi2r6Vinlen!s6$ri2s3Va!sC%si2t3Vn!s3%ti2u3Vh!yf%ui2v3Vi!'_@$vi2w3V!#b}%wi2x3Vsl!s3$xi2y5Vlo!#`o%yi2z4V!#`T&zi2{7Vhshif!'aY${i2|6Vhmas!sU%|i2}3Vh!sq%}i2~3Vh!sa%~i306Vw!sP'30i313Vp!sP$31i324Vwsz!s4$2i333Vw!sA%3i343Vw!sk$34!$-%<fC!#7L&2!#7L,2O2dO3Q1=efB!~d$!~{/!'{W0AO1O1S;CQ1YO2Q:bQ1=eQ;BQ1=e!$}b0!sp&!#uT-!#hN'0Q:p!#iE60Q:t!#iE-;C!#sC+!#JX,!+Z$$:p!s/'tQ!+Y|$!#Jf%!#v'-fE!#v$:!#5:-354Lil!~Y$35i364Lai!s4%6i374Ln!s4&7i383L!wq%38i393L!w9&9i3:3LIN!s3$:i3;5Lstrm!s5$;i3<3LHD!s3$<i3=3LPV!s3$=i3>2LW!s2$>i3?2LS!s2$?i3@3Ls!{<$3@i3A2HLpB013Ai3B2HK!s2$Bi3C2HW!s2$Ci3D3HRI!s3$Di3E1s!s1$Ei3F1m!s1$Fi3G4reg!s?%Go").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_call : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more -> 0 <= more <= 65536 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
    /\ LREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw (W + (ds_strstart s + ds_lookahead s))
    /\ getr R 12 = zw more /\ getr R 1 = zw (addr! (AddrU.f_fill_window + 0x20c)) /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s more HRI HW HK HL H10 H11 H9 Hmore. open_fw. open_wf HW. open_lregs HL.
  pose proof HRI as (Hz & _). cellS Hz dsl_window C96. cellS Hz dsl_lookahead C180. trim.
  run_open 20%nat [false; false; false; false] [RVal (EVar 34); RVal (EVar 43)]
      [(10, EVar 37); (11, EVar 41); (9, EVar 42)] [(41%nat, 65537); (42%nat, 65537); (43%nat, 65537)]
      [ds_strstart s; more; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [eapply LREGS_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (9%bv : reg) as A9.
  split; [exact A10|]. split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A12|].
  split; [exact A1|]. split; [exact A9|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition rb_layout : list (Z * nat) := [(8, 8%nat); (16, 8%nat); (24, 8%nat); (32, 8%nat); (40, 8%nat)].
Definition rb_vals (more : Z) : list Z := [ws; S + 5932; more; S; (addr! (AddrU.f_fill_window + 0x20c))].
Definition RBF (more : Z) (m : word -> option byte) : Prop := fields s6u_segs m (sp - 144) rb_layout (rb_vals more).
(* 1.4 UBSan: read_buf's 48-byte frame sits under fill_window's 96-byte one (1.3.1: under 80) *)

Lemma rb_layout_within : layout_within rb_layout 48 = true.
Proof using . vm_compute. reflexivity. Qed.

Lemma RBF_keep : forall more m m' G,
  RBF more m -> agree_out G m m' -> disj_franges G (sp - 144) 48 -> RBF more m'.
Proof using HFW.
  intros more m m' G HF Hag Hd. open_fw. unfold RBF in *.
  eapply (fields_agree_out s6u_segs G); [exact HF | exact rb_layout_within | exact Hag | exact Hd | lia | lia].
Qed.

(* [comment removed for export] *)
Definition RBREGS (regs : bvmap 5 word) (buf len : Z) : Prop :=
  getr regs 8 = zw strm /\ getr regs 2 = zw (sp - 144) /\ getr regs 19 = zw buf /\ getr regs 9 = zw len
  /\ getr regs 20 = zw 3 /\ getr regs 21 = zw 32 /\ getr regs 22 = zw 2 /\ getr regs 23 = zw 261
  /\ getr regs 24 = zw (ws + -262) /\ getr regs 25 = zw 1.

Lemma RBREGS_via : forall regs R buf len (l : list reg),
  RBREGS regs buf len -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [8; 2; 19; 9; 20; 21; 22; 23; 24; 25]%bv = true ->
  RBREGS R buf len.
Proof using .
  intros regs R buf len l (A8 & A2 & A19 & A9 & A20 & A21 & A22 & A23 & A24 & A25) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X19 & X9 & X20 & X21 & X22 & X23 & X24 & X25 & _).
  unfold RBREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Ltac open_rbregs H :=
  let H' := fresh "HQ'" in pose proof H as H';
  destruct H' as (Q8 & Q2 & Q19 & Q9 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25).

(* [comment removed for export] *)
Lemma RI_below : forall m m' s,
  RI m s -> CSTL s -> agree_out [(sp - 272, 176)] m m' -> (forall x, m x <> None -> m' x <> None) -> RI m' s.
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros m m' s HRI HK Hag Hgr. open_fw.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof HK as (_ & _ & _ & Kin & _). pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  eapply (RI_transport m m' s s [(sp - 272, 176)] HRI HK Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. left. lia.
  - intros; exact I.
  - apply (zst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_W m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_PV m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_HD m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (zst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (zst_keep_IN m _ s _ HRI HK Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].
Local Ltac cell_tower_at :=
  match goal with
  | |- cell _ ?m ?a ?w ?v =>
      match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
  end; cell_tower.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition rb_clob1 : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition rb_clob2 : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma rb1 : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (W + (ds_strstart s + ds_lookahead s)) -> getr regs 12 = zw more ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x20c)) -> getr regs 9 = zw more ->
  0 <= more <= 65536 -> cs_avail_in (ds_strm s) <> 0 ->
  let ai := cs_avail_in (ds_strm s) in
  let len := (if more <? ai then more else ai) in
  exists R m',
    (len = 0 /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
     /\ RI m' s /\ LREGS R /\ getr R 10 = zw 0 /\ getr R 9 = zw more
     /\ (forall r : reg, reg_in r rb_clob1 = false -> getr R r = getr regs r))
    \/ (0 < len /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m' s6u_rom)
     /\ RI m' (set_strm s (cset_avail_in (ds_strm s) (ai - len))) /\ RBF more m'
     /\ RBREGS R (W + (ds_strstart s + ds_lookahead s)) len /\ getr R 18 = zw len
     /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0x60)) /\ getr R 10 = zw (W + (ds_strstart s + ds_lookahead s))
     /\ getr R 11 = zw (INP + cs_next_in (ds_strm s)) /\ getr R 12 = zw len
     /\ (forall r : reg, reg_in r rb_clob2 = false -> getr R r = getr regs r)).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s more HRI HW HK HL H10 H11 H12 H1 H9 Hmore Hai ai len. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_avail_in Z8. cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 (cs_avail_in (ds_strm s)) ltac:(lia)) as Hu.
  open_ub HUB.
  apart 0%nat 5%nat.
  subst ai len. trim.
  (* [comment removed for export] *)
  destruct (Z_lt_le_dec (cs_avail_in (ds_strm s)) more) as [Blt|Bge].
  2: { (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with more
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    destruct (Z.eq_dec more 0) as [M0|M0].
    + run_open 40%nat [false; false; false; true] [RVal (EVar 41)]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      eexists R, _. left. split; [lia|]. split; [exact Hms|].
      split.
      { lazymatch type of Hms with msteps _ _ (mkst _ _ ?m1 _) =>
          assert (Hag : agree_out [(sp - 272, 176)] m m1)
            by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
                apply agree_out_refl);
          apply (RI_below m m1 s HRI HK Hag); intros x Hx; repeat apply wbytes_grows; exact Hx end. }
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
      symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
      split.
      { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
        split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
        rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
        repeat split; assumption. }
      split; [rewrite A10; f_equal; lia|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
    + run_open 40%nat [false; false; false; false] [RVal (EVar 41); RVal (EAdd (EVar 38) (EVar 44))]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
      lazymatch type of Hms with context [Z_to_le_bytes 4 ?e] =>
        rewrite (Z_to_le_bytes_eqm 4 e (cs_avail_in (ds_strm s) - more)) in Hms
          by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
              rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]) end.
      eexists R, _. right. split; [lia|]. split; [exact Hms|].
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?m1 _ _) _) =>
        assert (Hag : agree_out [(sp - 272, 176)] m m1)
          by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                             | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
              apply agree_out_refl);
        pose proof (RI_below m m1 s HRI HK Hag ltac:(intros x Hx; repeat apply wbytes_grows; exact Hx)) as HRI1
      end.
      split.
      { eapply RI_updZ; [exact HRI1 | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
        apply zsl_upd_avail_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
      split.
      { unfold RBF, rb_layout, rb_vals.
        eapply fields_write_other; [ | exact rb_layout_within | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                   | rewrite length_Z_to_le_bytes; lia ].
        cbn [fields]. repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (19%bv : reg) as A19.
      symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18. symex_reg HR (1%bv : reg) as A1.
      symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
      split.
      { unfold RBREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [exact A19|]. split; [exact A9|].
        rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
        repeat split; assumption. }
      split; [rewrite A18; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A1|]. split; [exact A10|].
      split; [exact A11|]. split; [rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia|]. fr_weak Hfr. }
  - (* [comment removed for export] *)
    replace (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) with (cs_avail_in (ds_strm s))
      by (destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    run_open 40%nat [false; false; true; false] [RVal (EVar 41); RVal (EAdd (EVar 38) (EVar 44))]
        [(10, EVar 37); (11, EVar 43); (12, EVar 42); (9, EVar 42); (1, ELit (addr! (AddrU.f_fill_window + 0x20c)))]
        [(41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 63)]
        [cs_avail_in (ds_strm s); more; W + (ds_strstart s + ds_lookahead s); cs_next_in (ds_strm s)]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try solve [rewrite Hu; destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) (2 ^ 31)); lia].
    lazymatch type of Hms with context [Z_to_le_bytes 4 ?e] =>
      rewrite (Z_to_le_bytes_eqm 4 e (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm s))) in Hms
        by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); rewrite ?szwrap_eqm by lia;
            rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]) end.
    eexists R, _. right. split; [lia|]. split; [exact Hms|].
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?m1 _ _) _) =>
      assert (Hag : agree_out [(sp - 272, 176)] m m1)
        by (repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia
                                           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
            apply agree_out_refl);
      pose proof (RI_below m m1 s HRI HK Hag ltac:(intros x Hx; repeat apply wbytes_grows; exact Hx)) as HRI1
    end.
    split.
    { eapply RI_updZ; [exact HRI1 | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
      apply zsl_upd_avail_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
    split.
    { unfold RBF, rb_layout, rb_vals.
      eapply fields_write_other; [ | exact rb_layout_within | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                 | rewrite length_Z_to_le_bytes; lia ].
      cbn [fields]. repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
    symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (19%bv : reg) as A19.
    symex_reg HR (9%bv : reg) as A9. symex_reg HR (18%bv : reg) as A18. symex_reg HR (1%bv : reg) as A1.
    symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
    rewrite ?szwrap32_small in A9 by lia.
    split.
    { unfold RBREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [exact A19|].
      split; [exact A9|].
      rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
      repeat split; assumption. }
    split; [rewrite A18; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A1|]. split; [exact A10|].
    split; [exact A11|]. split; [rewrite A12; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_copy : forall regs m s len more,
  RI m s -> fw_wf ws hs s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0x60)) -> getr regs 10 = zw (W + (ds_strstart s + ds_lookahead s)) ->
  getr regs 11 = zw (INP + cs_next_in (ds_strm s)) -> getr regs 12 = zw len ->
  0 < len -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  len <= 2 * ws - ds_strstart s - ds_lookahead s ->
  let off := ds_strstart s + ds_lookahead s in
  let bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len in
  let bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len) in
  let w' := arr_upd (ds_window s) off bytes in
  exists R, msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
                             (mkst R ((waddr! (AddrU.f_read_buf + 0x60)) : word) (wbytes m (zw (W + off)) bs) s6u_rom)
    /\ RI (wbytes m (zw (W + off)) bs) (set_window s w') /\ CSTL (set_window s w')
    /\ RBREGS R (W + (ds_strstart s + ds_lookahead s)) len /\ RBF more (wbytes m (zw (W + off)) bs)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r)
    /\ rdn s6u_segs (wbytes m (zw (W + off)) bs) (zw (W + off)) (Z.to_nat len) = Some bs
    /\ bZ bs = bytes /\ length bs = Z.to_nat len.
Proof using HD2 HFW HINP HLFimg MEMCPY PV2 ROM_local.
  intros regs m s len more HRI HW HK HQ HBF H1 H10 H11 H12 Hlen0 Hlen1 Hlen2 off bytes bs w'. open_fw. open_wf HW. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _ & _ & _ & Hin).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold zsl_input in Hin.
  assert (Hrd : rdn s6u_segs m (zw (INP + cs_next_in (ds_strm s))) (Z.to_nat len) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m INP (arr_len (cs_input (ds_strm s)))); try lia. exact Hin. }
  assert (Hlen : length bs = Z.to_nat len) by (subst bs; apply fbytes_length).
  apart 2%nat 6%nat. apart 0%nat 2%nat.
  destruct (MEMCPY m regs (W + off) (INP + cs_next_in (ds_strm s)) (Z.to_nat len) bs (zw (addr! (AddrU.f_read_buf + 0x60))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 H10 H11 ltac:(rewrite Z2Nat.id by lia; exact H12))
    as (R & Hms & A10 & Hfr).
  symex_pc_lit_in Hms.
  exists R. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_upd; exact Kwl).
  assert (Hib : forall i, cs_next_in (ds_strm s) <= i < cs_next_in (ds_strm s) + Z.of_nat (Z.to_nat len) ->
                0 <= arr_get (cs_input (ds_strm s)) i < 256).
  { intros i Hi. apply (wf_ib _ _ _ HW). lia. }
  assert (Hagc : agree_out [(W + off, off + len - off)] m (wbytes m (zw (W + off)) bs)).
  { replace (off + len - off) with (Z.of_nat (length bs)) by lia. apply memcpy_agree_out; lia. }
  split.
  { eapply (RI_updW m _ s w' off (off + len) HRI HK).
    - exact Hagc.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window s)) off bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w' bytes.
      rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Kwl, Hlen, arr_slice_length.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat len))), (Z.ltb_spec i (off + Z.max 0 len)),
        (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth by (try lia; exact Hib).
      unfold arr_slice. rewrite arr_slice_nat_nth by lia. all: try (f_equal; lia). }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|].
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m _ _ HBF Hagc). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split; [exact Hfr|].
  split.
  { rewrite <- Hlen. apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia. }
  split; [|exact Hlen].
  subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. exact Hib.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_ck : forall regs m s len dst, ds_wrap ds = 1 ->
  RI m s -> CSTL s -> RBREGS regs dst len ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 + 2 ^ 17 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_adler32) : word) m s6u_rom)
    /\ RBREGS R dst len
    /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0x94)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s len dst Hwrap1 HRI HK HQ Had Hlen Hdst. open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  pose proof HRI as (Hz & _). cellS Hz dsl_wrap C48. cellZ HRI zsl_state Z56. cellZ HRI zsl_adler Z96.
  rewrite Kwr, Hwrap1 in C48. trim.
  runx_open 20%nat [false; false; false; false] [RVal (EVar 32); RVal (ELit 1); RVal (EVar 44)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (19, EVar 43); (9, EVar 42);
       (20, ELit 3); (21, ELit 32); (22, ELit 2); (23, ELit 261); (24, EAdd (EVar 39) (ELit (-262)))]
      [(42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 64)]
      [0; len; dst; cs_adler (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try solve [rewrite Q2; f_equal; lia].
  exists R. split; [exact Hms|]. split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12.
  split; [exact A1|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_adler : forall regs m s P (d : list byte) adler len more,
  RI m s -> CSTL s -> RBREGS regs P len -> RBF more m ->
  rdn s6u_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> adler_canon adler ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0x94)) -> getr regs 10 = zw adler -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0x94)) : word) m' s6u_rom)
    /\ RI m' s /\ RBREGS R P len /\ RBF more m' /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s P d adler len more HRI HK HQ HBF Hrd HP HPl Hdl Hcan H1 H10 H11 H12. open_fw. open_rbregs HQ.
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (ADLER m regs adler P d (sp - 144) (zw (addr! (AddrU.f_read_buf + 0x94))) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold ADLER_FR6U; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 Q2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  unfold ADLER_FR6U in Hag. replace (sp - 144 - 128) with (sp - 272) in Hag by lia.
  split.
  { apply (RI_below m m' s HRI HK); [|exact Hgr].
    eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx |- *. lia. }
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m m' _ HBF Hag). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler P d Hcan) by lia. reflexivity. }
  exact Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rb_st : forall regs m s A len more,
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x94)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s A len more HRI HK HQ HBF Hni Hnl Hti H10 H18 HA Hlen Hmore st1 st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 + -40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 + -32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 + -24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 + -16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 + -8) in F40 by lia.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx_open 30%nat [false; false; false]
      [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41); (10, EVar 44)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); A; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* E14: +0x60 with wrap 2: `beq wrap, 2` at +0x78 taken, +0x98: a0 := strm->adler, a1 := buf, a2 := len, jal crc32
   (ra := +0xa8) *)
Lemma rb_ck2 : forall regs m s len dst, ds_wrap ds = 2 ->
  RI m s -> CSTL s -> RBREGS regs dst len ->
  0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  0 <= len <= 65536 -> 0 <= dst < 2 ^ 63 + 2 ^ 17 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_crc32) : word) m s6u_rom)
    /\ RBREGS R dst len
    /\ getr R 1 = zw (addr! (AddrU.f_read_buf + 0xa8)) /\ getr R 10 = zw (cs_adler (ds_strm s)) /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s len dst Hwrap2 HRI HK HQ Had Hlen Hdst. open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  pose proof HRI as (Hz & _). cellS Hz dsl_wrap C48. cellZ HRI zsl_state Z56. cellZ HRI zsl_adler Z96.
  rewrite Kwr, Hwrap2 in C48. trim.
  runx_open 20%nat [false; false; true] [RVal (EVar 32); RVal (ELit 2); RVal (EVar 44)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (19, EVar 43); (9, EVar 42);
       (20, ELit 3); (21, ELit 32); (22, ELit 2); (23, ELit 261); (24, EAdd (EVar 39) (ELit (-262)))]
      [(42%nat, 65537); (43%nat, 2 ^ 63 + 2 ^ 17); (44%nat, 2 ^ 64)]
      [0; len; dst; cs_adler (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try solve [rewrite Q2; f_equal; lia].
  exists R. split; [exact Hms|]. split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12.
  split; [exact A1|]. split; [exact A10|]. split; [exact A11|]. split; [exact A12|]. fr_weak Hfr.
Qed.

(* E14: the crc32 call (Crc6u.crc32_run6u from rom_local6u's DU/Ck-window conjunct); frame 112 below read_buf's *)
Lemma rb_crc : forall regs m s P (d : list byte) crc len more,
  RI m s -> CSTL s -> RBREGS regs P len -> RBF more m ->
  rdn s6u_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) <= 65536 -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = zw (addr! (AddrU.f_read_buf + 0xa8)) -> getr regs 10 = zw crc -> getr regs 11 = zw P ->
  getr regs 12 = zw (Z.of_nat (length d)) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m' s6u_rom)
    /\ RI m' s /\ RBREGS R P len /\ RBF more m' /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s P d crc len more HRI HK HQ HBF Hrd HP HPl Hdl Hc H1 H10 H11 H12. open_fw. open_rbregs HQ.
  pose proof HRI as (_ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HROMm).
  apart 0%nat 2%nat.
  destruct (Crc6u.crc32_run6u_rl ROM ROM_local m regs crc P d (sp - 144) (zw (addr! (AddrU.f_read_buf + 0xa8))) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; eapply mapped_sub; [exact MF | lia | lia])
              ltac:(unfold Crc6u.CRC_FR6U; lia)
              HROMm ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 Q2 H10 H11 H12)
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  unfold Crc6u.CRC_FR6U in Hag. replace (sp - 144 - 112) with (sp - 256) in Hag by lia.
  split.
  { apply (RI_below m m' s HRI HK); [|exact Hgr].
    eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx |- *. lia. }
  split; [eapply RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split.
  { apply (RBF_keep more m m' _ HBF Hag). apply disj_franges_cons; [lia | apply disj_franges_nil]. }
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  exact Hfr.
Qed.

Lemma rb_st2 : forall regs m s A len more,
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 10 = zw A -> getr regs 18 = zw len -> 0 <= A < 2 ^ 64 -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st1 := cset_adler (ds_strm s) A in
  let st2 := cset_next_in st1 (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s A len more HRI HK HQ HBF Hni Hnl Hti H10 H18 HA Hlen Hmore st1 st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 +-40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 +-32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 +-24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 +-16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 +-8) in F40 by lia.
  assert (HRI1 : RI (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm s st1)).
  { eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_adler; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK1 : CSTL (set_strm s st1)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  assert (HRI2 : RI (wbytes (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (zw strm)
                    (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    change (set_strm s st2) with (set_strm (set_strm s st1) st2).
    eapply RI_updZ; [exact HRI1 | exact HK1 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI1)))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx_open 30%nat [false; false; false]
      [RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43); RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41); (10, EVar 44)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); A; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* E16: the raw path from memcpy's return. +0x60: the state pointer and wrap = 0, so neither checksum call (`beq wrap, 2`
   at +0x78 not taken, `bne wrap, 1` at +0x80 taken) and on to +0xac: next_in += len, total_in += len (UBSan's pointer
   checks), the epilogue, back to fill_window + 0x200. strm->adler is not written. *)
Lemma rb_tail0 : forall regs m s len more,
  ds_wrap ds = 0 ->
  RI m s -> CSTL s -> RBREGS regs (W + (ds_strstart s + ds_lookahead s)) len -> RBF more m ->
  0 <= cs_next_in (ds_strm s) -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  getr regs 18 = zw len -> 0 < len <= 65536 -> 0 <= more <= 65536 ->
  let st2 := cset_next_in (ds_strm s) (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (set_strm s st3) /\ CSTL (set_strm s st3) /\ LREGS R
    /\ getr R 10 = zw len /\ getr R 9 = zw more
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s len more Hw0 HRI HK HQ HBF Hni Hnl Hti H18 Hlen Hmore st2 st3.
  open_fw. open_rbregs HQ. open_cstl HK. open_ub HUB.
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  pose proof HRI as (Hz & _ & MF & _ & _ & _ & _ & MZ & _).
  cellS Hz dsl_wrap C48. rewrite Kwr, Hw0 in C48. cellZ HRI zsl_state Z56.
  cellZ HRI zsl_next_in ZN. rewrite Z.add_0_r in ZN. cellZ HRI zsl_total_in Z16.
  unfold RBF, rb_layout, rb_vals in HBF.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 0 8 8%nat _ HBF eq_refl eq_refl) as F8.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 1 16 8%nat _ HBF eq_refl eq_refl) as F16.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 2 24 8%nat _ HBF eq_refl eq_refl) as F24.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 3 32 8%nat _ HBF eq_refl eq_refl) as F32.
  pose proof (fields_nth s6u_segs m (sp - 144) _ _ 4 40 8%nat _ HBF eq_refl eq_refl) as F40.
  clear HBF. cbn [nth rb_vals] in F8, F16, F24, F32, F40.
  replace (sp - 144 + 8) with (sp - 96 +-40) in F8 by lia.
  replace (sp - 144 + 16) with (sp - 96 +-32) in F16 by lia.
  replace (sp - 144 + 24) with (sp - 96 +-24) in F24 by lia.
  replace (sp - 144 + 32) with (sp - 96 +-16) in F32 by lia.
  replace (sp - 144 + 40) with (sp - 96 +-8) in F40 by lia.
  assert (HRI2 : RI (wbytes m (zw strm) (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    eapply RI_updZ; [exact HRI | exact HK | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz))))) | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : CSTL (set_strm s st2)) by (unfold FillWin6uA.CSTL in *; dsred; exact HK).
  trim. apart 1%nat 5%nat. apart 0%nat 5%nat.
  runx_open 40%nat [false; false; false; true; false; false; false]
      [RVal (EVar 32); RVal (ELit 0); RVal (EAdd (EVar 38) (EVar 42)); RVal (EVar 43);
       RVal (ELit (addr! (AddrU.f_fill_window + 0x20c))); RVal (EVar 32); RVal (EVar 45);
       RVal (EAdd (EVar 32) (ELit 5932)); RVal (EVar 39)]
      [(8, EVar 37); (2, EAdd (EVar 33) (ELit (-48))); (18, EVar 41); (9, EVar 41)]
      [(41%nat, 65537); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 65537)]
      [len; cs_next_in (ds_strm s); cs_total_in (ds_strm s); 0; more]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: try solve [rewrite Q2; f_equal; lia].
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ; [exact HRI2 | exact HK2 | | reflexivity | in_LF | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6uA.CSTL in *; dsred; exact HK|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (10%bv : reg) as A10. symex_reg HR (9%bv : reg) as A9.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|].
    rewrite (Hfr 20%bv eq_refl), (Hfr 21%bv eq_refl), (Hfr 22%bv eq_refl), (Hfr 23%bv eq_refl), (Hfr 24%bv eq_refl), (Hfr 25%bv eq_refl).
    repeat split; assumption. }
  split; [exact A10|]. split; [rewrite A9; f_equal; lia|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Definition rb_clob : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma rb_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more ->
  0 <= more <= 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x20c)) : word) m' s6u_rom)
    /\ RI m' (fst r) /\ CSTL (fst r) /\ LREGS R
    /\ getr R 10 = zw (snd r) /\ getr R 9 = zw more
    /\ (forall x : reg, reg_in x rb_clob = false -> getr R x = getr regs x).
Proof using ADLER HD2 HFW HINP HLFimg HUB Hwrap MEMCPY PV2 ROM_local.
  intros regs m s more HRI HW HK HL H10 H11 H9 Hmore Hai r. open_fw. open_wf HW. open_cstl HK.
  destruct (rb_call regs m s more HRI HW HK HL H10 H11 H9 ltac:(lia)) as (R0 & Hms0 & HL0 & Z10 & Z11 & Z12 & Z1 & Z9 & Hfr0).
  destruct (rb1 R0 m s more HRI HW HK HL0 Z10 Z11 Z12 Z1 Z9 ltac:(lia) Hai) as (R1 & m1 & Hrb1).
  subst r. unfold read_buf. cbv beta iota zeta.
  set (ai := cs_avail_in (ds_strm s)) in *. set (len := if more <? ai then more else ai) in *.
  assert (Hlen : 0 <= len <= ai /\ len <= more) by (subst len; destruct (Z.ltb_spec more ai); lia).
  assert (Elen : len = (if more <? ai then more else ai)) by reflexivity.
  assert (Eai : ai = cs_avail_in (ds_strm s)) by reflexivity.
  clearbody len ai.
  destruct Hrb1 as [(L0 & Hms1 & HRI1 & HL1 & A10 & A9 & Hfr1)
                   | (Lp & Hms1 & HRI1 & HBF1 & HQ1 & A18 & A1 & A10 & A11 & A12 & Hfr1)].
  - (* [comment removed for export] *)
    rewrite L0. cbn [Z.eqb fst snd].
    exists R1, m1. split; [eapply msteps_trans; [exact Hms0 | exact Hms1]|]. split; [exact HRI1|]. split; [exact HK|]. split; [exact HL1|].
    split; [exact A10|]. split; [exact A9|].
    intros x Hx. rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    set (sa := set_strm s (cset_avail_in (ds_strm s) (ai - len))) in *.
    assert (HKa : CSTL sa) by (subst sa; unfold FillWin6uA.CSTL in *; dsred; exact HK).
    assert (HWa : fw_wf ws hs sa).
    { subst sa. destruct HW; constructor; dsred; try assumption; subst ai; lia. }
    (* [comment removed for export] *)
    destruct (rb_copy R1 m1 sa len more HRI1 HWa HKa ltac:(subst sa; dsred; exact HQ1) HBF1 A1
                ltac:(subst sa; dsred; exact A10) ltac:(subst sa; dsred; exact A11) A12 ltac:(lia)
                ltac:(subst sa ai; dsred; lia) ltac:(subst sa ai; dsred; lia))
      as (R2 & Hms2 & HRI2 & HK2 & HQ2 & HBF2 & Hfr2 & Hrd2 & HbZ & Hlen2).
    revert Hms2 HRI2 HK2 HQ2 HBF2 Hrd2 HbZ Hlen2. subst sa. dsred. intros Hms2 HRI2 HK2 HQ2 HBF2 Hrd2 HbZ Hlen2.
    set (bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len)) in *.
    set (bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) in *.
    set (w' := arr_upd (ds_window s) (ds_strstart s + ds_lookahead s) bytes) in *.
    set (m2 := wbytes m1 (zw (W + (ds_strstart s + ds_lookahead s))) bs) in *.
    set (s2 := set_window (set_strm s (cset_avail_in (ds_strm s) (ai - len))) w') in *.
    (* [comment removed for export] *)
    destruct (rb_wrap_cases _ Hwrap) as [W0|[W1|W2]].
    { (* E16: a raw stream, no checksum *)
      destruct (rb_tail0 R2 m2 s2 len more W0 HRI2 HK2 HQ2 HBF2
                  ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                  ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(lia) ltac:(lia))
        as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
      exists R5, m5.
      split.
      { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms5]. }
      cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W0. cbn [Z.eqb Pos.eqb].
      dsred. intros HRI5 HK5.
      split; [exact HRI5|]. split; [exact HK5|].
      split; [exact HL5|].
      split; [exact E10|]. split; [exact E9|].
      intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    { pose proof (wf_ad1 _ _ _ HW ltac:(lia)) as Hcan. pose proof Hcan as ((Hc0 & Hc1) & _ & _).
    destruct (rb_ck R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W1 HRI2 HK2 HQ2
                ltac:(subst s2; dsred; lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HQ3 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_adler R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) len more HRI2 HK2 HQ3 HBF2
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                Hcan C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
      as (R4 & m4 & Hms4 & HRI4 & HQ4 & HBF4 & D10 & Hfr4).
    rewrite HbZ in D10.
    pose proof (adler32_model_canon (cs_adler (ds_strm s)) bytes) as ((Hn0 & Hn1) & _ & _).
    (* [comment removed for export] *)
    destruct (rb_st R4 m4 s2 (adler32_upd (cs_adler (ds_strm s)) bytes) len more HRI4 HK2
                ltac:(subst s2; dsred; exact HQ4) HBF4
                ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                D10 ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                ltac:(unfold adler32_upd; lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
    exists R5, m5.
    split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
      eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W1. cbn [Z.eqb Pos.eqb].
    dsred. intros HRI5 HK5.
    split; [exact HRI5|]. split; [exact HK5|].
    split; [exact HL5|].
    split; [exact E10|]. split; [exact E9|].
    intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity. }
    (* E14: gzip, strm->adler := crc32(adler, buf, len) *)
    pose proof (wf_ad2 _ _ _ HW ltac:(lia)) as Hc2.
    destruct (rb_ck2 R2 m2 s2 len (W + (ds_strstart s + ds_lookahead s)) W2 HRI2 HK2 HQ2
                ltac:(subst s2; dsred; lia) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HQ3 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_crc R3 m2 s2 (W + (ds_strstart s + ds_lookahead s)) bs (cs_adler (ds_strm s)) len more HRI2 HK2 HQ3 HBF2
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                Hc2 C1 C10 C11 ltac:(rewrite Hlen2, Z2Nat.id by lia; exact C12))
      as (R4 & m4 & Hms4 & HRI4 & HQ4 & HBF4 & D10 & Hfr4).
    rewrite HbZ in D10.
    assert (Hcr : 0 <= crc32_upd (cs_adler (ds_strm s)) bytes < 2 ^ 32).
    { apply crc32_upd_range. intros b Hb. rewrite <- HbZ in Hb. try unfold bZ in Hb.
      apply in_map_iff in Hb as (x & <- & _). pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
      cbn in Rx. lia. }
    destruct (rb_st2 R4 m4 s2 (crc32_upd (cs_adler (ds_strm s)) bytes) len more HRI4 HK2
                ltac:(subst s2; dsred; exact HQ4) HBF4
                ltac:(subst s2; dsred; lia) ltac:(subst s2 ai; dsred; lia) ltac:(subst s2; dsred; lia)
                D10 ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HL5 & E10 & E9 & Hfr5).
    exists R5, m5.
    split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
      eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
    cbn [fst snd]. subst s2 w' bytes ai. revert HRI5 HK5. dsred. rewrite Kwr, W2. cbn [Z.eqb Pos.eqb].
    dsred. intros HRI5 HK5.
    split; [exact HRI5|]. split; [exact HK5|].
    split; [exact HL5|].
    split; [exact E10|]. split; [exact E9|].
    intros x Hx. rewrite (Hfr5 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr4 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr1 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr0. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

End Walk.
End FXG.
