(*         (ZD2_U, deflateSetDictionary,           ): part C, setdict's fill and insert loops from the first
   fill_window call (deflateSetDictionary + 0x1c8) to the final stores (+ 0x2c4):
     fill_window(s); while (s->lookahead >= MIN_MATCH) { <insert loop, SetDict6uB.is_loop>; s->strstart = str;
       s->lookahead = MIN_MATCH - 1; fill_window(s); }
   is Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). Each pass that loops again read at least one
   byte (lookahead goes from 2 to >= 3), so the fuel lasts; SetDict6uM's facts keep fill_window's precondition. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import SetDict6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import SetDict6uN.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_SetDict6uC () := KReplay.lz_vm "#$nJC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U:SetDict6uA3SRI!sqj2SC!ukgFillWinModel5fw_wf!ucX!vk@9ds_w_size!t$s<ds_hash!t'$!y<25Logic2eq00C8!tEUPropExec4getrK!zbD!{w>1Z!{p/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zw!sjZ!y7'em5fp_sp!z}_6Segs6u8s6u_segs!wx83and00C56Stdlib6ZArith6BinInt1Z2le!sB<3po!u]e4fp_S!x<@1!tO=add!tOY8DSLayout8dsl_SIZE!u?hW!vf>t!txcp_window!v,=mul!z5hPV!tzb6p_prev!t[hHD!t[ehead!t[d7fp_strm!t]e!sl^Z!x|'z!zvk5fp_IN!t]b5zp_in!#9fe6ZIface7arr_lenI!~w?!#<$s8cs_input!t#s7ds!xc%!#?%q6wf_wsr!xrhwf!tlwhsr!s}s5wf_ni!wis:cs_next!{,i!u#4a!u#t;cs_avail!u$v8wf_inlen!#Gd_!sx&6uA5ub_S8!#:W;6modulo!t;o1!ssj8ub!}p$!svs8!svj6ub_hd2!stnpv!stoinp!#4Lc3zs!#AsY6MemRel9!s7$_o!#8#W!uP72LFC!#Gs7notK!#SDB2!#MP9x00I!#MPT6CatSim6msteps!#N;amks!vA`!#K8%7s6u_rom!#VG;4bool!#K<=3leb!#6-r<ds_looka!#D;\9!#OH$Tac6reg_in!xZ<4list!#Q>3!sF31K!v?A2!#F2gmapS!|M`6mapped!#S?@;bv_unsigned!#</vws!s|xl!y}s9ds!#Nf&!t~r!#Cs$z!u#s>!u#+!#[zk!w+3p!w+t7ds!#Pp$!t|r8wf_wmask!y,x_!t$$!#5K;sub!wDwh!|Hxh!xBxhead!xBwh!xBw!#d='!t'k!u+/9!x$$hif!#QCs=!#fD'!t+k!#4T2ins!|Nwinser!v,t;!#TJ$star!v't7wf_look!}7wsl!s|wm!x$t>ds_match_!w%x5wf_ih!u's8!z,%_h!#69ww!~1xigh_wate!#Ygwt!#Wfwtota!#Wfv7wf_wrap!u&s7ds!s~%!#g%`=dsl!#KR,!#Ou65proj1!t6b;dsl_scalars!sqg!#DU$A!sqb9dsl_prev!sohheadA!#i4a;z!vFd!sq'9zsl!#gj%!#N1^4cell!#P+;3na!#Pk>!sE$!#v4<8leb_spec!#TM;8BoolSpec00!t3,5Lists7ListDef6Forall02I!u]Y!#SP$8sidecond00C!snac_denot!#U-b3mkEC!vv<app!#V7cNoVals!#^Rdfam!ucdF0'K!x,i5!snY!$%i,4expr02!t^j!#YPB1K!$6~?5Instr;branch_!uXp1!~v`<cell_read_at!#9/78eq_ind_r!#bD7!$/&$0I4!~z&9micromega:ZM!s1';!#37$!tj$!$7t=!#]Z$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!yj%!tXK!sQ77EnvRing5PE!{P%!stC3Op2!{/?!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!$5U72eq!t<8!sr-=!sr0C!xi<4find!#rl<of_nat!sF<9mod_smallK!{,M!w5E5Psatz06!sOK!sxL5!sOK7!uFN1!},@3!sD@1!},F8!{$E3!{$I3!spE5!sIE!u&G5!sJF!u'J!t`F7!#px^3rdnC!#9Gb2ed!#ssC1!$K/:?!s<26BvBase=bytes_le_to_Z!#D+B1!#C<_9scs!#C=h=!t^%_of_rev!#4m73and!t~[!t7,7pins_ok!#9A<prod00I!#>kh0K!t6A1!yZevv!v2c8vb_goalsI!#KW?!$6lf;Lmatch!#fU%b_range!s~r2wb!txsp!txzpb!xnd3vf!{{d8f!xo&!|ldrg!so$!#Pb_6region00K!slg!#58`7flat_ok!#Pa<snd!t0`6sok!t/@fs!#6\c8!w]&!xNd;symex!#E:$!{rV!$YN5B3sdC!tec4RVal!yD`9sym!$\j%1!z{asentry!#97Z!t]5!#YN`3run!xcd!uH$!t]%!ze<6length!$H}=N00!$,W@5bv_eq!}earegs_ok!}Hb_reg!#5bdchange!$3pc7sr_pins!uJ`5sr_i!#4Wainv!vyc4s_pc!sh`9mem!#EI^!v-+_log!#S,9x01!#Z8;tra!wQb6sr_ge!#7zc:!$9w$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma sdo_stay : forall f s, ds_lookahead s < MIN_MATCH -> setdict_outer f s = s.
Proof using .
  intros f s H. destruct f as [|f]; [reflexivity|]. cbn [setdict_outer].
  replace (MIN_MATCH <=? ds_lookahead s) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity.
Qed.

Section SDC.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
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
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.
Local Abbreviation SRI := (SetDict6uA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6uA.SC ds).
Local Abbreviation sd_fw :=
  (SetDict6uA.sd_fw mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 ROM_local MEMCPY MEMSET ADLER HUB HINP HLFimg).
Local Abbreviation SRI_strstart := (SetDict6uA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_lookahead := (SetDict6uA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation is_loop := (SetDict6uB.is_loop mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HUB HLFimg).
Local Abbreviation IREGS := (SetDict6uB.IREGS S sp p).
Local Abbreviation IINV := (SetDict6uB.IINV ds).

Local Ltac open_fw := open_fwpre HFW.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [base] = the pinned registers: SetDict6uB.SP inside the loops (s6 = 31, s7 = 2 at zlib 1.4), SP0 before them *)
Definition SP0 : list (Z * expr) := [(8, EVar 32); (2, EVar 33)].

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
Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs SetDict6uB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs SetDict6uB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac prep HRI :=
  open_fw; open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped _ S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0.

(** the model side of the outer loop: fill_window's precondition, a 16-bit ins_h, and the room BSI needs:
    strstart - block_start + lookahead + avail_in only moves between its terms *)
Definition OI (s : deflate_state) : Prop :=
  fw_wf ws hs s /\ 0 <= ds_ins_h s < 2 ^ 16 /\ ds_block_start s < 2 ^ 62
  /\ ds_strstart s - ds_block_start s + ds_lookahead s + cs_avail_in (ds_strm s) <= 2 ^ 62
  /\ 0 <= ds_high_water s <= 2 * ws.

(** the outer loop's registers at + 0x204 (1.4): s0 = S, sp, s6 = 31, s7 = 2, a3 = lookahead *)
Definition OREGS (regs : bvmap 5 word) (s : deflate_state) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 31 /\ getr regs 23 = zw 2
  /\ getr regs 13 = zw (ds_lookahead s).

(** + 0x1e0 .. + 0x200: hash_shift <= 31, window != NULL, str = strstart, ins_h, n = lookahead - 2, ~window *)
Lemma oh_entry : forall regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x224)) : word) m s6u_rom)
    /\ IREGS R s (ds_strstart s) (ds_lookahead s - 2) /\ IINV s (ds_strstart s) (ds_lookahead s - 2)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK (HW & Hih & Hbs & Hq & _) (O8 & O2 & O21 & O22 & O13) H3. prep HRI. open_wf HW.
  assert (HIV : IINV s (ds_strstart s) (ds_lookahead s - 2)).
  { unfold SetDict6uB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [lia|]. split; [lia|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_hash_shift C144. cellS Hz dsl_window C96. cellS Hz dsl_strstart C172. cellS Hz dsl_ins_h C128.
  run_open SetDict6uB.SP 14%nat [false; false]
      [RVal (EVar 41); RVal (EVar 34); RVal (EVar 42); RVal (EVar 43)]
      [(13, EVar 44)]
      [(41%nat, 32); (42%nat, 65537); (43%nat, 65536); (44%nat, 65537)]
      [ds_hash_shift s; ds_strstart s; ds_ins_h s; ds_lookahead s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
  symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
  split.
  { unfold SetDict6uB.IREGS.
    split; [rewrite (Hfr 8%bv eq_refl); exact O8|]. split; [rewrite (Hfr 2%bv eq_refl); exact O2|].
    split; [rewrite (Hfr 22%bv eq_refl); exact O21|]. split; [rewrite (Hfr 23%bv eq_refl); exact O22|].
    split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A11; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [exact A12|].
    split; [rewrite A13; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A14; apply zw_eqm; rewrite lxor_m1_mod64 by lia; rewrite Z.mod_small by lia; reflexivity|].
    rewrite A15; rewrite ?szwrap32_small by lia; reflexivity. }
  split; [exact HIV | fr_weak Hfr].
Qed.

(** + 0x2ac .. fill_window: strstart = str, lookahead = 2, a0 = s, the call (ra = + 0x2bc) *)
Lemma oh_tail : forall regs m s v,
  SRI m s -> SC s -> getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 31 -> getr regs 23 = zw 2 ->
  getr regs 11 = zw v -> 0 <= v <= 65536 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x2d0)) : word) m s6u_rom)
                 (mkst R ((waddr! AddrU.f_fill_window) : word) m' s6u_rom)
    /\ SRI m' (set_lookahead (set_strstart s v) 2)
    /\ getr R 1 = ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) /\ getr R 10 = zw S
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s v HRI HK O8 O2 O21 O22 O11 Hv. prep HRI.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  run_open SetDict6uB.SP 8%nat (@nil bool) NoReads [(11, EVar 41)] [(41%nat, 65537)] [v]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  eexists R, _. split; [exact Hms|].
  split.
  { apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|].
    unfold SetDict6uA.SC, FillWin6uA.CSTL in HK |- *. dsred. tauto. }
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(** + 0x2bc: a3 = lookahead; loop again (+ 0x1e0) while lookahead > 2, else on to the final stores (+ 0x2c4) *)
Lemma oh_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 31 -> getr regs 23 = zw 2 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) m s6u_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                       else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m s6u_rom)
    /\ getr R 13 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_SetDict6uC ()) [] "#'Msp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005NS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf1f0O9g006Y!s<$f1O2g007cg009;S1B!s<$O1g00:US1C!s5&f2O3g00<2S1D!tg%<LS1Ef5g00=MS1FQ!un$>0S1G!tv$S1Hg00>NS1Ig00>jS1JQ15Q1HO2dO3!tB$?MS1Kp,1SO1O3Q!s~$Q1Ef6Q!st$Q1G!vM/LQ1IQ!sj&L!sj&Q1K!u^$!sf17!sf11Q!w]%MO1S1NO1S1O!sq-O!sq,!sW$1!s%-!tH&P!s,%QO1S1RO1S1S!t</8!t<-1Q!t4%TO1S1U!t4-U!t4/LO1S1V!vm$@Qg00AXS1W!t|'!s%+1!yQ71!s/1!tr,XO1S1YO1!s$/S1ZO1S1[!s<3\!t:71Q!sO5]!tc:1Q1Z!sR1O1S1^!sT78!sJ1_!z_CHFWO<g00BdS1`g00C?S1aQ1_!xU%2S1bQ1a!s3$g00C[S1cQ1L!wB'!wh$dO1O2S1eO2S1f!y}$D8Q1WQ1\Q1]Q1^Q!tSJQ1`Q1ag00E>S1g!zd$2S1h!s:&\S1ip,1Sg00F9S1jO2S1kQ1eO2!tA$GA!tAZg00HGS1lQ1gg00HcS1mp,1p!uJ%nQ1aQ1iQ!s:'g00IkS1o!uy$!}n'O2S1pO2!tZ$S1q!t]$JH!ux]!tX%KOS1r!tX,s!tX'!s:&Q!tA+!t>$LU!t>cM\S1t!t>,u!t>'!s:&Q!uk&!#4L&O2!tM/Nb!tMcOkS1v!tM,w!tM'v!w?+Q1!t@/R9!t@cS@S1x!sI$!tA%yQ1l!tA$!s;'g00TES1zg00UWS1{g00V5S1|g00WNS1}!v$'!sd$~!tk/Xf!y4,!vQ,!s,$g00Z=!u1WS20O4!u6'!~U/:!~G$2!s'$2O1S23!zY024!sX$!t],!#391!s%$22!#3:,25O1S26O1S27O2S28!uJ$[D!uJ<Q!ti23!sH/O2S29!s@$C!tQ1!t0%:O1S2;O2S2<!t5$\[S2=!t8C!x0&^1S2>Q!wO-S2?!sk$_LS2@!t}Igg00`bS2A!sn1BO2Q1lQ2BQ!#5F+9O1S2CO2S2DO2S2E!t9$b>S2F!t~FiQ2?Q!s}%~!s_$cW!x_%!xZ+3HUBO4Q1DQ!z%$ddS2Gp,1SQ1HO2Q1gO3g00eD!s\:lQ!#61&g00fQ!sL>!|b+!sQ$ga!tU>Q2G!sT+!tU0i1!s\C!#3='L!s\,j?!s\Cr!s\6kM!s\:yfIQ!#B_HKfJO9!#8:$l[S2!#7B/fL!t,0fK!sP'm`S2Ig00ng!t'3dsO4S2J!tH%fLO3!yc$<g0101S2K!uF$@!sD&0O1g010JS2LQ1?O1S2MO3O1S2NQ!sP'fNf1O1Q!s?%!#E9$i201xpB1120!u9&L!#6q$g010lS2OQ1=!s%$`g011FS2PQ1Wg012IS2Qp,2fxfOQ1FQ1;!~N-1!#>g01!s842Q1PO1S2RO1S2S!~l'T!~y/U!s3/VQ1IO3S2WfNg013JS2XO5Q!tO'0g014US2Y!v9%55S2Z!#>v&!#Az$2[g015RS2\fMO1O2!u$4!#A6-!t}'!t^/!t[/]!t[&^!un71Q!u01_!sS&`n010!s#$20000fNQ2XO5!x?&!#EF&0!#EF,YO1S2a!sd&bO2S2cQ1KQ!u8&1O3Q16Q15O1S2dQ1DQ2Yg016oS2e!v-$86S2fQ2dQ2bg018VS2gQ2dO1S2hO3S2i!xO$96S2jO3S2k!tR,2f1O2S2lQ1EfQf1O2O3!y@'11r!y@$!y6$i221RpB0122O2f0Q!{R2N!{R1M!{R$Q2IQ!{4+O!{4'Q!z`/Q!z`4!z[0O!#>N&!sr1P!sr8R!srAP!xx$!{H-Q!{C$!ym+SQ2WfRQ!z%1Q!y|$Q2ZQ2[Q2\fQ!sk%^Q!xP4R!xP4!x0+Q!x0&2dQ!wA+!w8%U!w8/!w3,!w-/!um-R!um8U!umAS!{g%!s]4V!s]ATO1!vJ>WQ2WfV!vJBU!vJ<V!vJ=U!vJ<Y!vJD!uX2X!uXAWO1g019V!#AjVg01:_S2m!sS,Q1jO3!|b$`Q1ap,1Sg01;cS2nQ1;f0O2S2o!#>9%oQ1kO2O2f4f1f2f1f0!|o%32Hx!uD$3!s+$0Q2mQ1<fZf0O1!s8%!t7+S2peQ2pg01<M!#>b6fYfV!#;F'1BfYO1!#CB,3g01=c!s^8ZfW!s^,zQ1{g01?9S2qfZ!y^%p!sd$@S!sd8[fX!#?O+1Ajf[O1!sY'CI!sY8\fY!t?4D_S2rf\!t?%!u+0F7!sk8]fZ!tF-GPf]!xJ$HjS2s!#Ex13O!y\$g01IG!sr8^f[!t_,Cf^!sC/!s^$J]!s^8_f\!u?4L3S2tf_!u?%!sk0MK!sk8`f]!u?-Ndf`O1Q2s!#Fa1!u:,PA!sm8af^O!#E_-1Q[S2ufa!tW%lQ!s2%Q2C!#>8%S9!sm8bf_!sm1TPS2vfb!sm%aQ!s2%g01UjS2w!s>%!sv$W!#F77fcf`O!#H3%Q2\fc!#DX$1X^!sT8dfaO!#Fa'wfdO1Q2\fd!zE'2g01Z4!s`8efb!u-1[JS2xfe!uu+!s2$Q2D!t}&\i!sm8ffc!sm1^?S2yff!sm+!s2$!sm,_X!sm8gfd!sm1`nS2zfg!sm+!s2$!#J,,:O1O2S2{O2O2Q!#Kz8fhfe!vi,>Q1}fhO1!#6n$!#Kf7fiff!tT-Q2AQ1}fi!#@C$|!tW&|!uB&Q!#K?8fjfg!wX,!tC$jO1O1!ss&j!tO&!{c$Q1|!s:-!v=$bL!s{8kfh!v=1cbQ1}fk!ti%}!ti&}Q!v-%g01e>!sn8lfi!sn1fVS2~fl!zk+!s2$Q1L!sm&gn!#@O/n!#@O&fmg01i;g01iV!sH;O8!#GG$jaQ1W!s?$pfm!tL$g01kl!s;6m5!s;6n>!s;$!#Lx'!#9^%1SQ1}fmO1O6g01oI!s`&2zp!s>'4O2!s$%fOO3O9g020R!sq&i!sf%!#Ez-N!#Eu'30O2S31g021TS32Q!s%'g0223S3!#Gc$34O1S35O1S36Q2\!t?$5g022R!#=n%n!}n%234S37!vy$!s=,!ws$!s2$Q2[O2!#>K+!sD$O3!s7,o!zl%YQ!sj/p!sj-p!sj+!#?m;uQ2WftQ2XO5S38!#?p2f!#?c8t!#?c<s!#?c;w!#?c6S39!#?f,1!u=,q!v@'XS3:g0249S3;g025AS3<Q1Wfsg026GS3=ftg027KS3>Q1{Q2fQ1{!x/$!s0&2sp!s1%!#a_'!s5'r!s51t!s51v!s51!#\g&!s6'!|M+!s6&C!s612\frO1Q2gQ1{O1O3!s$5g027hS3?!s0$8oS3@Q2q!s[%t!s,%r!s,$!~d%r!vu$4g02:4S3AO4S3BO3S3Cg02;8g02<@S3DQ!zO-!s%m6O1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aQ30Q36Q!ugB!sR$bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO4S3lQ2fQ!z&$=HS3mg02>PS3ng02?0S3og02?bS3p!#nx$3qQ!s\%rQ2gQ3;O1O3S3sg02@jS3t!zg$Q31Q!~f%!xE$!s,$f4g02B4S3u!yD-1{!#A3%!|V%f0O3i241z!|-$4S3vQ1Ig02BRS3w!sM$gg02BnS3xO1g02CZS3yQ!s3&D:S3zQ1{f!|s${g02DXS3|!zM$g02E6S3}g02EZS3~!s;'FES40g02FdS41Q41g02GDS42g02GdS43Q1{g02HOS44!tz$3O2S45g02I2Q45!z\$IYS46O7g02J9Q!t$&Q42O2S4!s;$[f0f2g02KMS48Q2YQ3nO2S49Q!#T>%2Kgf0f2O2Q3nO3dg02LS!t:$gf1O3O4S4:i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#Iu$8!w&+f0f0O3pB1128f0Q2\ftO1O1i297__arith!se$9i2:;liafast_de!t1%:S4;Q2G!w}+!#?]$oQ1Hg02M!|@%O!uj$<O2S4=g02MRS4>!sW'4<Q1IQ3wp-0!t^$!s%'2fQ3xg02N5S4?g02NaS4@!w;%OJS4AQ1{Q3EO2Q!s<$Q!s7&5O2S4B!s:14O2S4CQ!sd'P3S4!#G7$2P\!t;$LO2S4E!sU'2Q33O1O2S4FO3!s;'!xL$G!#4[$S4HO3g02QES4IO2!{R$xO1O3Q!z0,R1S4J!tR$!s+,g02ROS4K!xv$f4!sA'!s6+!za%3O2O4S4LO4!sI+!s?%!vb$Mf4!sX'O4O4f1!t//Q!t&C!v$$N!s_$!sm0S4OQ!{u,RmS4P!zn,0Q!{f$Q42Q3}!s=8!{s'SQS4Q!tF$!{y$2SO2S4RQ45!vM$T4S4Sg02T[S4T!sW%U>S4U!wI,V!s_&12Q14!wI%WO3S4XO4Q46O7S4YQ2LQ41O1Q!tpVQ!t:&gO2S4ZQ4S!}^$!t$&[!t$Bg02UaS4\!tDV!t9%!uP'2RO1S4]O2S4^!tL&!sfB^!sf$R!sS&O7S4_!u}C!tv9g02VES4`!sB7f6O6S4a!tYBW!tY$!ve$27O2S4b!td-c!td,!vE94[!t,B5g02ViS4dg02WPS4e!s<$VQ10Q19O1O3!t<-fO8!s$%Q47Q4:!#5W$!#5K$!#5B$!#5:$i2;4__x!#B5$;i2<4__x!#X_$<i2=4__x4!s4$=i2>4__p!#5r$>!#4=21aQ1if3f0O2!#yX$f!#5+%g!#J?$f!zm$h!#JO'!|z%iQ1af4f5O!#bS$f7!s6$!vZ$!s7$Q4iQ1lf4!#M?%!#D='!s+5128!s+$;!s+$<!s+$=!s+$>f0Q24Q2wftO1Q2v!s,$!#Bq,\ftO1f?f@fAfeO9!#7p$!#7a$O3O6O8Q2OQ3y!#lc$4jQ4j!#FH&>Q4j!~p$X3Q1WftQ1KQ1ig02Y3S4kQ3=fuQ!#E?~!#E?Vs!#E?@Q3?O3Q!#E5$!sQ$t!s,%r!s,$!#E5$!#I+$4Q3AO4S4lQ3aO2Q30O2O1Q36O4g02Z7Q4jf0O2!$1e%{g02ZYf0O1Q4kQ4lQ3kO2O3O2i2?2bs!yi$?O2S4meQ!#I$%Q3BQ3lO4S4neQ3:Q3;Q3CQ!#Aq+!#;\$!uL$!#9V$!#9T&Q3{!#7S&!#5\]2[O2S4o!#5\/!}v+!sfAVQ4d!s[,!}7C!|K&2[!|I%l!|I&!{?/!#?Y'!#;&$p!za/Q1lQ4k!vK$qO2S4q!s4'kO2S4rO2!vo1rO4eg02[V!vn%O2S4sO6O6g02\7S4!#EZ&B!#FU$Q3lQ3s!#B%$ueQ4ug02]>S4v!sB$!s}$tQ4lO3S4w!sX'r!sa,!#Fc+4xO3S4yf0O4Q!t3%tQ4lQ4yO4S4zeQ4zg02^LS4!#BO$<Q1Efv!#qd&HQ1IO3O2S4|Q!$:S-`!sR6L!sR+}!$:@-S4~!sV9O!sV'50Q1SO3S51!sO9U!sO+2Q1VO3S53Q3wO2S54O2S55O2fpQ4{Q4~Q55foQ4{Q51Q54fn!s1$3Q3wfmQ1IO4!s$%!t4,!uL$!w|$=fv!#36~!#36Wt!#36L!sQ$t!s,%r!#6d$|Q1}!#GR$!#36&56Q3aO2!x01!ws$Q4kQ5!#Nf$bO1S57!sL350!sL-pQ1RO1S58!sL42!sL-q!sD&3w!#Z`&S59eQ59eg02^gQ56fvQ2fg02_oS5:!#4W$`OS5;O2S5<g02aWS5=Q1{Q5;Q1HQ3aO4Q2fQ5<Q!s=,LQ57!s=6OQ58!s=6UQ3qO4Q2gQ5<!vs,S5>O3S5?eS5@Q5?Q4{!uI$hQ1l!#\P1!s%~!s%N2:!#]|&!s$wS5AO1S5BO1S5CO2S5DO2S5E!v1$!#?#%!$?}&5F!vA$2sp!$#z%5A!sh%GO2S5HO2S5I!s^/Q!$=m,5JQ1l!|`,!t9%KO2S5L!sY's!sH$r!sH0MO2S5N!sH'u!sH$t!sH0OO2S5P!sH'w!sH$v!sH0QO2S5R!sH'!$9i$!}T+!sI%SO2S5T!u21!}g'O2S5U!s[$!#eq+!ut$25!ut%VO2S5WO2S5X!sh1C!sh-Y!sh$C!sh26!sh%ZO2S5[O2S5\!sh02\fu!se%]!#ap%uO1Q!sU%^O2S5_!#5o%`O2S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5h!{S$hQ5D!#RH/!#=mT!#G}<!#IJ93O6S5iO7S5j!#Hj+[!#=HB!#G#$S5k!#G&&!#FQ&0O!$'d$5lQ4h!#Ep3>S5mf0!#GO$!~181!s+-TO1S5n!{}5oO!$E5%5pp,1SfnO3!#>L0!v_w5i!#A$A!#R3$5!#Aq%5oO2O3Q4SQ!#Kg/dO1O3S5q!#Kj+5r!#B0I5Q4d!t''CO2!#QK&5s!wqI!wn+!#gZ$1if0Q!vh+O2S5tQ1lf!},'u!x$5f0Q1h!w67O4S5vQ4{Q5IQ5g!s/$FQ5H!wMy!#TjF_O2!#F105i!#F6,!{BK!{?1_!{?'!{<8f0Q1fp,2spfo!zK~!zKM5Q4SQ!y}-!yzVG!yz+!ywWf0!yo&!yl&G!#ID0!vU,b!vU8O4S5w!ya$LQ5f!s/$JQ5K!yj~!yj<Z!#L8/!ybdl!#5{,!yb<q!#<~'fm!yf:!#Vz+2fQ3xQ4?!#cW&D!s+$EQ4CO3!s:'FQ4GO3S5xO3Q!#bn0S5y!v`+!#aG0!#am1Mf2!#aE+S5z!s5/O4!~,}23O2S5{!#^^,1Q17!#<k$|!w\'!#:z94O6S5}!ww/!#;{P!s|95O6S5~!#8]JT!s/$VQ5|O3!#8`$!}N75s!#]=D!s+$;!yh%i2@4__p!#]I$@S60!y%0!#4c$23f1O2f!#\E%!$%{%f!$Wc%f2O!$W[+Q1lf2Q5C!}['S61!#\C9>!s+$@S62f0Q1nQ28!#B\-!zs'hfmO6!~-263!}}$NQ5eQ4{Q1sQ5M!#Wf|V!#W[8!}gES6!y{%aQ1Lf0!}Z4S65f0!#G2'p,3PV2O2!}X5Q60Q!vB%s!vB2r!vB+l!vB56!vB$PQ5d!vB$uQ5O!sv'4Q!tI%t!tI+HD!tI8!xx0!~<5!~B02Q5z!#m8$!~%'!#=-}!$8T&S67!wd$W!#6R'!}Y]!}>MX!}3m!}'%!}$6!uY&!},+!|UCf0Q1uQ2<!#KF-!xN&fgfk!y658!y6$RQ5c!y6$wQ5Q!y6&5kQ!#H%+!$WN,!#H-&4]!#Ge%69!~U&!sK+fj!#Gg~!#GgY69!#Gg&!wx;!#FtZ!uw+O2Q!#Fg:w!v;<O4S6:!wL$TQ5b!wL$yQ5Sf[!}36!#=68!#x{$6O2S6;!s:'!#z+'CQ5x!#\D%!#y-8!}}1L!#wJ-!#x792Q4N!#ws2!#6[`!#wf,12Q1X!~3%<!s9'YO2S6=!#Ll%!s9%4O2S6>!#743!#C,pSQ6=!#>O'a!t6E!swG<!u&a!#?$97O6!{sJ6>O3Q4d!#4e=!#4iO<!s+$=!#4u<!#tv,2f3!#E}%1`Q4if5O2Q4iQ1`f8Q1l!#u@$4!#?%/4!#?%,!#tOR!#5g+yQ2EQ2BQ2?Q1~!#[W+fdfefffiO:!}E3?!}E$XQ5a!s/$UQ5W!#JG~!#JG9!#Ey%!#Q'm23!#JGB!#?@-fh!#Q0~!#Q0P!#~1,!#Q0UV!#Q0b!#|%&lf1!st$!vZ94!vZ=O4S6@!yc$\Q5`!s/$YQ5[!yl~!yl;!#Aa%!#Wqn!#@2%!yqC!#?{,fg!yq~!yqS!#O{$;!y:,!yyWZ!#_#+6A!y|[;!y|-ZO2S6B!vh99!vh=O4S6C!yv$_Q3!#X?$]Q5^fA!w%0!#?1:6;Q4H!#>h=O!wPD!$5BC!$2eE!$1I+6A!#:,_!uc24g!#g|+3O2Q1a!#9g$!#R,$6!s6$!~I-3!wK$!#9mR!$/>'wO1Q2v!s,$!$/>/wO1fBfDfhO8!x#1!#zf,!s$/!#m=-g02b7S6DQ3=fw!#zt~!#ztWu!#ztL!sQ$t!s,%r!s,$!#zt$uO1!#zt+6EQ3`O2S6F!wW$Q6F!#hw$2!#pH/6DQ6EQ3bO2S6G!sO&G!#bL$!sO8cO2S6H!sO&H!sx>dO2S6I!sO&I!sO>eO2S6J!sO&J!sO>fO2S6K!sO&K!sO>gO2S6L!sO&L!sO>hO2S6M!sO&M!#;0$!sO8iO2S6N!sO&N!#4^$!sO8jO2S6O!sO&O!sO'!#~%+!s$/S6PeQ6Peg02c;Q6EQ2fQ5:g02dDS6QQ1{O2S6RQ5=Q!s4$Q3`Q5CO4S6!zj$!s@0bQ5GO4S6T!s@4c!sZ&U!s@4d!s@&V!s@4e!s@&W!s@4f!s@&X!s@4g!s@&Y!s@4hQ5VO4S6Z!s@4iQ5ZO4S6[!s@4j!s@&\Q2gQ6RO1S6]!{{7S6^O2S6_eQ6_Q4!#UP-g!|9&w!|9%!s,$r!#3U$!|9$w!#T'$`Q33f0O6S6a!w{&aQ1GQ2!sC$bO!$=6$120S6c!t$$!t-F6`!$Jn&!t#%d!t#&d!#:@%!sw'e!swO4!sr%f!sr&f!sr2g!srO5!sr%h!sr&hQ!u_1i!#{q$6!{1$kO2!$,W$dcS6l!sz&f0!$]I%!#@U-gg02f;S6m!sK-S6n!t3&n!t30eQ6ceQ4{Q6eQ6k!t/%gMS6o!t|&!t/<heS6p!sK-S6q!t/&q!v00eQ6e!t/%gQ6jQ1{Q6o!uy&!t&9Q6p!sF-S6r!s}&r!s}3g!s}%i!#dV%6lQ6`!sy;m!sB&S6s!su&s!u}3ie!$6>2!uf0j7S6tQ3=fy!#:M~!#:MW!yk$!#:MH!zE7!#:D'u!}8%3S6v!vC&v!vC0!{@36tQ6u!|p-3S6w!s_&w!ws0!s_:4!sZ%x!sZ&x!sZG5!sZ%y!sZ&y!to1!$7/,6zeQ6zeg02k<Q3=fx!w}~!w}Yv!w}M!sQ$t!s,%r!s,$!#69$v!#?L,Q!#7`23Q6b!s=6!wu%Q2;!sB64!s=95!sp%!#8G,2S6{eS6|Q6{Q4{g02lEQ1WfxQ6uQ5=g02mMS6}!$_,$nSQ!$dU$!#eH'!$-9&S6~O3S70Q2jO4S71O4S72!#Id%!#6;%!$rM%!$/:%6~O2Q2{O2!#M~a!$1G,!#^%E!#eV130O2!$Rj+!#M8N5l!uM&1if1!sn%!#T08!$15%p!#Pko!$/vK!ue16~!$0~4;!uvZt!x:%f1!x8,!#h48h!uv7!${8-1iQ4k!~p$aO2S73!vl&!t-%Q73!t/,O2eg02oYS74Q6uQ70O2eQ2Yp-0g030^Q!ze$Q71O3g031;!{,'g032?!sC-S75O4Q!sj&5O2!$t5,101eQ72!#96$g032\!{r+2fQ5:!sl%O2S76Q7!~R$76O!sy$7O4S78eS79Q78g033eS7:p,2fxQ1Wg0351S7;Q3FQ2f!$ho$Q2gQ2Y!sc%<Q2fQ1>Q5;O1g036<Q3k!#3Y%!s;%!sM%=Q5>Q6^Q77fzQ!#5T~!#5TPx!#5T@S7>Q3?!#5U%!sR$t!s,%r!s,$!#5U$x!#5U$S7?Q3AQ2VQ2WfyQ2Xg037AS7@Q3pQ2]O1S7A!wP$;Q3D!#5T%!s4+!$h>%!s9'57!sB-5!sP06!s40E!s40F!s40G!s4,a!s=-I!sK0J!s40K!s40L!s4,k!s=-N!sK0O!s40P!s40Q!s40R!s40S!s40T!s40U!s4+58!s='q!sF-X!sT0Y!s40Z!s40[!s40\!s40]!s40^!s40_O!y-$!z~$3!s$aS7BQ2gg038JS7CO1!x[$jO1S7DQ!#;%$!#N~'!#Nm'!#N\'!#NK'!#N:'!#N%'!#Mp'!#M_'!#MN'6\Q!#<u4!#;>$5BO1O1S7E!#=&<!sB84!s=95!s=96!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=%!#Ug8!s$cS7F!t?$}Q70Q2gQ6}!#:n$G!~}$:Q6}Q6}O2O1S7H!sF'Q2fQ5:!s%';!#ZW$7IQ6QO2S7JQ5;O2S7KQ5=Q!s4$!s/$IQ6QQ5=!sV%!#F%$O4Q36O4Q3kO4Q2gQ7K!tJ%LO9S7MQ4yQ48Q5:g039PS7NQ3y!$bi$2S7O!sz$!s9+Q!sU$O4S7PO2Q1DQ7Og03:YS7QQ1WQ!#=t$3nQ7<Q7=g03;ZQ2V!#=H$g03<fQ1{Q7>O2Q77O5S7RQ2!$c|%8Q7PO3dQ49g03=FS7SQ16f0O1Q16f1O!$bF'6f2O1f1f0!$jJ&Q2nf3f2O2!s/%1O2O3S7T!#Bf$!sI,!#oi$!s/$!$k/+6f3O1!sA$!%5R%S7UQ7T!sB&4O1!t$$!sB&g03=d!%L@%3f0n20!#Ai&12!s-%0i2A2b!#T_$Ai2B2b!$r]$Bi2C1n!s1$CS7VQ!uR47UpB112A!s+$B!s+$CS7Wf0Q1;Q2WQ1KQ2VO1S7XQ48!uG$V!wD%!uR$!sK%!uT$Q1;Q7XO2O3dO4i2D1HpB212DS7Yf4f3!u4&L!%9k-g03>HS7ZQ3=f{!#Pc~!#PcWyO!#PcK!sQ$t!s,%r!s,$!#B4$y!#i1-7[g03?MS7\Q7MO1S7]!y`%`Q!%\g&Q!%\b$3@QS7^g03AYQ5>g03BaO2S7_Q7]O!z'$jO3S7!%<R'lQ1Ef}!z<'a!#I|,1!w&%CdS7bQ1WfzQ7[Q7MO4!%>+1{Q2Wfz!%>+$7c!%>+,!$ev$!u/$DhS7d!u/&eO2O1g03EjS7fQ7[fzg03G1S7g!sG&hO3!%>J%!#VA$!z>$2!%?X1!xf%|!xf~!xfYz!xfM!sQ$t!s,%r!s,$!xf%z!xf0iQ!xY0!x$2~!x$'j!x$2Q!w{%{Q7i!w{7|Q2Wf{!w{&k!w{5iQ!wn%Q7fQ7if{Q!w\:!%D4=}Q2Wf|!t1&l!%D4-^!s=&!%Cs7{!#MF$!%Cs4p+01@f!%Cv67mO!%\^/!y7-~!y7~!y7Y|!y7M!sQ$t!s,%r!s,$!y7%|!y70n!y7?p+01A!y:'o!y:9}Q7n!y:7~Q2Wf}!x/&p!y:5n!y:/nf}!y:5!wN+!x&$!wQ~!wQY}!wQM!sQ$t!s,%r!s,$!wQ%}!wQ0qQ7]f1!wQ51E!#=w$!wW&B!wW'r!wW9~Q7q!wW6!vc%2Wf~!wZ&s!wZ+1!wZ'q!wZ/qf~!wZ3!}f=!tg$Q2W!yH$!t/&t!}l0!s@,!}o7!tl$!}r?D!}r9u!}r0!yD+B!yD~!yDX!uV&!yGJ!sT+t!s0+r!s0'!yP$!vM,!yS'vQ7]f3!yS86!yS-E!yS'w!yS8!vZ&!vb$C!vb~!vb\A!vbPA!vb+A!vb+A!vb/A!vb0x!|E:C!{?&B!{?&y!{?+4!|H'x!|H/!{t&!|K3!w`57!w`-F!w`'z!w`<C!w`&D!w`~!w`\B!w`PB!w`+B!w`+B!w`/B!w`0{!w`:D!w`&C!w`&|!w`+5!w`'{!w`/{!sS%!w`0!#5'@F!t0&E!t0&}!#5'3E!#5'?D!#5'>Hf1O2S7~!#5-380!#5-/!yM29!yM$7~O3S81!yD<F!yD&G!yD~!yD\E!yDPE!yD+E!yD+E!yD/E!yD/82!yD:G!x:&F!x:%83!x:+8!yD&82!yD-82!sS%!yD1!w%/G!w%&H!w%~!w%\F!w%PF!w%+F!w%+F!w%/F!w%04!w%:H!w%&G!w%&!&#0+9!w%'4!w%/4!sS%!w%-!}EAJ!t-&I!t-&6!}E4I!}E@H!}E?L!#?J787!#?J0!xk'I!xk&J!xk~!xk\H!xkPH!xk+H!xk+H!xk/H!xk08!xk:K!wc&J!wc&9!wc+<!xk&!vP%K!vP~!vP\I!vPPI!vP+I!vP+I!vP/I!vP0:!{Z/:!vB%!{Z0!vi3L!vi&K!vi&;!vi+=!{3$]O1S8<!sH,O3S8=f0!$5K%!su%!s[3!wF+L!wF~!wF\J!wFPJ!wF+J!wF+J!wF/J!wF0>Q7A!wF+>!vU&gQ7CO1O3S8?!wN<M!wN&L!wN&@!vq+>Q!wF%!s@%!#3<&ef0O1Q8=Q7VQ!#cP'^Q8<!#cH&]!#cH2^!#cH'8<!#cH%!#cC$!#>-&F!sM$]Q!&\\%;!sj$dO3S8AQ8<O3Q3uQ1<Q8<Q1<!u75O!u7&!&?R$S8B!u7+@f0!s?,O3i2E1b!yV$ES8Cf1Q2^f0O6!sx5N!sx&M!sx&D!sx+?!#7%%!s@%O3g03H4S8E!#7v=P!ss&O!ss&F!#7v3O!#7v?NO1O1S8G!#7y:Rf1O2S8H!#7|4I!#7|&f@Q4{!|A'!v=-!tN&!&C'7@Q2bO2!tU,M!tU%J!tU21EfB!#IY,Q!#9V8Kf0g03HN!t&+!%Ot$2a!xa'5Q2a!xa&LQ2deS8MO2S8N!~30O!~3~!~3\M!~3PM!~3+M!~3+M!~3/M!~3-g03HlQ7BQ8MO2!~:$8Jf<Q8MO1!|z$<Q8JO2O6!wQ&8NQ!we$!%US-A!x4$S8OQ!yW41EfC!x$$!yQ3!||'G!sL$DQ1<!#]i$!uf%O!#?E$!|U%!tU'GO2Q8O!|[%dQ2kf;f1g03J0f1Q2iQ2iQ49f0O5O2i2F2Hr!sd$F!s+$1O4i2G3A1!$5X$GS8PO4O4i2H3Hms!s:$!#oQ%i2I4__rc!s4$I!sc$Hi2J4Hinv!s4$J!&?:$n211100001012!s/$0!#9+$Di2K3Hf!tL%K!sSEL2H!&Iq$L!sRC!|u&!sL&0!sL-!#sH$i2M1e!u-$Mi2N4Hsok!s4$Ni2O3Hfb!s3$Oi2P3Hv!s3%Pi2Q5Hpin!uy%Qi2R4Hsc0!s4$Ri2S3Hs!v$%S!#D}5!&,'0^!&+j+!&+$-ei2T2H!x8%T!#tc$lQ!&+4$!&-?$!%ad+!%}5%Q3mQ2jQ3oQ!%|q&8Q!#x6'3S8RQ!%|l?Q!%|g/3vQ4;Q4=Q!%wJ4!sL$!%2+q!$fy$o!$fq&8S!$c[C!%qa,f!$cYDQ1{Q1lf0!%cx$8TQ!%kk-2O2!%5v$!%kF7!%by0f@!$>K1!%j[$4meQ!%fA/!wA,!vS_!u~-!$k@FV!$ADIQ1{Q8TQ1af!&9q$!ub/Q!%eP2aQ4rQ4q!%e:18QO4eQ!%e,$Q!%e$68RO3O4S8UeQ8UQ!%d{$!%dn'8QQ4xO3S8V!%d[28VO4S8WeQ8WQ!%[j'5EQ5hQ!%KJ-!%Dj-!%9n-!%6^-!%0Z-!%+@-!$z,-!$sK-!$lV>!x,d!$o'D!w[&!$nb0!z8%wO1f5O!%8X/!$iU<!$az%Q!$^B%!$M3$79Q78Q!$C[+Q!$CV-2jQ!$CV+8XQ!$C20!$A8$!$@j2Q!$@e%_O1S8YQ7B!#FM&Q7DQ7FQ7GQ!$/v,7LO9S8ZQ8VQ48Q!$-[3!s@$O4S8[!$-[&Q!$-V1!td%!$-6/8[!$-6$Q!$&B<Q7ZQ7[Q7\Q8ZO1S8\!$#[7Q7^Q7_Q8\!$#G+8]Q!$#33Q!$#-,8Z!#Q5'!#~r7Q7d!tA&^!#a1'[fzQ7g!s=&_O!#~cH7iQ!u+08]Q!#{r?!tg/!#{^7!t_-if{Q!tW:!#:S5!#{J0`!#{J+!#z]:7n!u15!#wi>!u1/!#wU7!u1-nf}!u15!tF'qQ8\!#tu,8]Q!#tX?!tF/!#tA7!tF-qf~!tF3!vI7!#t#/`p!#t#-!#s747vQ8\!#pH,8]Q!#p'?7x!u%0!#lz7!u%-!#lz%!u+3!t:,!#l]>7{!t:0!#iT7!t:-!#iT%!t:0!v>7}!v>4!#i:'!#hG48]Q!#h3?82!tr/!#e&8!tr,!#e&&!tr1!#e&084!sx0!#ay7!sx-!#ay%!sx-!uj6!#a_0!uj$!#a_'!#`o<88!tX0!#]f48:!tX/!#Zw%!tX0!s`%!#Z]2_O1S8!tT$!#Z]+a!#Z]D8>Q8Y!#LZ$!#WY1!#W?0!t$$!#W?7a!#W?/`Q8`!#W?&_!#W?2`!#W?+`!#W?=_!#W?,_!#Q\%bQ8`!#W?+`Q!#VN$`!#VN,!#V40!t~$!#V4&Q!#V/4!#Um0!sT$!#Um'!#TwF!sX$!#Tw'8Kf0Q!#M_$!uG$!#MX%!s+$!#MP%!s+$J!#LGGK!sLH!#M;c!tl$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#L`D`!#L`9!s/$Tf0O1n200212E!tR%2!t[$!s'$i2U2b!tZ%U!s+$Ei2V4C18!s:%Vi2W5Vwr!&F7%Wi2X3Vti!s3$Xi2Y6Vinlen!s6$Yi2Z3Va!sC%Zi2[3Vn!s3%[i2\3Vhw!s3$\i2]3Vi!&F:$]i2^3V!#RW%^i2_3Vsl!s3$_i2`5Vlo!#PI%`i2a4V!#P-&ai2b7Vhshif!&Gi$bi2c6Vhmas!sU%ci2d3Vh!sq%di2e3Vh!sa%ei2f6Vw!sP+fi2g3Vp!sP%gi2h4Vwsz!s4$hi2i3Vw!sA%ii2j3Vw!sk%ji2k2MS!s2$ki2l3MS!vN%li2m3_H!xq%mi2n3Hg!#T/$n!yF+0!yF9i2o2_!zf%o!yL7!sR1p2H!&N2$p!zF?!#VF$q4UIN!yn%qi2r4UPV!#Fy$ri2s4UHD!s4%si2t4UST!%1l$ti2u4UST1!s4$ui2v3US!s3%vi2w3US!sN%w!$=I=F!#3Y&V!#3Y,VO2dO3Q1<ef!#:C$!{0/!&sa0DO1O2Q8AQ1<eQ8bQ1<e!$eu0f!#}A41Ef0Q8L!#`Z&f!#}E,!#Ex,!&|4$8LQ2h!#<B$jO3!#bH-fH!#`h6!#VK/x4Lil!w&%xi2y4Lai!s4%yi2z4Ln!s4&zi2{3L!z;&{i2|3L!y[&|i2}3LI!~[%}i2~5Lstrm!s5$~i303LHDpB2130i313LPV!s3$1i322LW!s2$2i332L!zE$33i343Ls!}^$34i353O2!t}$35i363O21!s3$6i37!u>&37i382O8!s2$8i392HW!s2$9i3:2HK!s2$:i3;3HRI!s3$;i3<1s!s1$<i3=1m!s1$=i3>4reg!s?%>o").
Qed.

(** + 0x1f0 (1.4; after the first fill_window): a3 = lookahead; < 3 goes to the final stores, else s6 = 31, s7 = 2 *)
Lemma first_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s -> getr regs 8 = zw S -> getr regs 2 = zw sp ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word) m s6u_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                       else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m s6u_rom)
    /\ getr R 13 = zw (ds_lookahead s)
    /\ (3 <= ds_lookahead s -> getr R 22 = zw 31 /\ getr R 23 = zw 2)
    /\ (forall r : reg, reg_in r [10; 13; 22; 23]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  ltac2:(KReplay.run1z (kr_t_SetDict6uC ()) [] "#'aip%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&!sU&?O1S1@pB1!tg%3ng005NS1Ap,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf1f0O9g006Y!s<$f1O2g007cg009;S1B!s<$O1g00:US1C!s5&f2O3g00<2S1D!tg%<LS1Ef5g00=MS1FQ!un$>0S1G!tv$S1Hg00>NS1Ig00>jS1JQ15Q1HO2dO3!tB$?MS1Kp,1SO1O3Q!s~$Q1Ef6Q!st$Q1G!vM/LQ1IQ!sj&L!sj&Q1K!u^$O1!tk$@Qg00AXS1M!sb'!s%+1!wO71!s/11!t:+NO1S1OO1!s$/S1PO1S1Q!s<3R!t:71Q!sO5S!tc:1Q1P!sR1O1S1T!sT78!sJ1U!x]CHFWO<g00BdS1Vg00C?S1WQ1U!vS%2S1XQ1W!s3$g00C[S1YQ1L!tG$1!s%1!v6&Z!s,%[O1S1\O1O2S1]O2S1^!x=$D8Q1MQ1RQ1SQ1TQ!tmJQ1VQ1Wg00E>S1_!x|$2S1`!s:&\S1ap,1Sg00F9S1bO2S1cQ1]O2!tA$GA!tAZg00HGS1dQ1_g00HcS1ep,1p!uJ%fQ1WQ1aQ!s:'g00IkS1g!v;$!|-'O2S1hO2!tZ$S1i!t]$JH!ux]!tX%KOS1j!tX,k!tX'!s:&Q!tA+!t>$LU!t>cM\S1l!t>,m!t>'!s:&Q!uk&!~d'O2!tM/Nb!tMcOkS1n!tM,o!tM'n!w?+Q1!t@/R9!t@cS@S!sI&!tA%qQ1d!tA$!s;'g00TES1rg00UWS1sg00V5S1tg00WNS1u!v$'!sd$v!tk/Xf!y4,!vQ,!s,$g00Z=!u1WS1wO4!u6'!~o/:!}A%xO1S1yO1S1z!zY1{!sX$!t],!#3S1!s%%y!#3T-|O1S1}O1S1~O2S20!uJ$[D!uJ<Q!ti23!sH/O2S21!s@$C!tQ2}O1S22O1S23O2S24!t5$\[S25!t8C!x0&^1S26Q!wO-S27!sk$_LS28!t}I_g00`bS29!sn1:O2Q1dQ2:Q!#5`+9O1S2;O2S2<O2S2=!t9$b>S2>!t~FaQ27Q!s}%v!s_$cW!x_%!xZ+3HUBO4Q1DQ!z%$ddS2?p,1SQ1HO2Q1_O3g00eD!s\:dQ!#61&g00fQ!sL>!|b+!sQ$ga!tU>Q2?!sT+!tU0i1!s\C!#3='L!s\,j?!s\Cj!s\6kM!s\:qfGQ!#@wHIfHO9!#8:$l[S2@!}6/fJ!t,0fI!sP'm`S2Ag00ng!t'3dsO4S2B!tH%fJO3!yc$<g0101S2C!uF$@!sD&0O1g010JS2DQ1?O1S2EO3O1S2FQ!sP'fLf1O1Q!s?%!#CQ$i201xpB1120!u9&J!#6q$g010lS2GQ1=!s%$Vg011FS2HQ1Mg012IS2Ip,2fxfMQ1FQ1;!~N-1!s+1!#A?1!s5%ZO1S2JO1S2K!~l&2L!s/'MO!#@$02NQ1IO3S2OfLg013JS2PO5Q!tO'0g014US2Q!v9%55S2R!#?8&!#?+$2Sg015RS2TfKO1O2!u$4!t}-!tL5U!tL&V!u_71!s211Q!u='!sl3W!sl&Xn010!s#$20000fLQ2PO5!xI&!#Ef&0!#Ef,OO1S2Y!sd&ZO2S2[Q1KQ!uB&1!s`&WQ2SQ!uV,!sr-1!#FZ01Q14O1S2\O1S2]O1S2^!t&&_O2Q1K!sN$[O1S2`O1S2a!#GM-!sq/1Q!si%bO1S2c!si&d!si&LO1S2eO3O2S2f!z$%Q16Q15O1S2gQ1DQ2Qg016oS2h!x-$86S2iQ2g!tz1!tw$jO1S2k!t/&lQ!sM%2Z!s/'_!s/'dg018VS2mQ2gO1S2nO3!s$%S2o!{6$96S2pO3S2q!uH,2f1O2S2rQ1EfOf1O2O3!|#'11r!|#$!{u$O2i221RpB0122O2f0Q!~;2L!~;1K!~;$Q2AQ!}u+M!}u'Q!}I/O!}I4!}D0M!#A7&!sr1N!sr8P!srAN!y1$!~1-Q!~+$!|V+QQ2OfPQ!|j1Q!|e$Q2R!yv&O!sk%VQ!{/4P!{/4!zg+O!zg6!so&!y4'2gQ!w^+!wU%S!wU/!wP/!wK/!v2-P!v28S!v2AQ!|=+!s]1T!s]ARO1!vg>UQ2OfT!vgBS!vg<T!vg=S!vg6S!vgCW!vgF!uu2V!uuAUO1g019V!#E5Vg01:_S2s!sS,Q1bO3!}F$VQ1Wp,1Sg01;cS2tQ1;f0O2S2u!#A\%uQ1cO2O2f4f1f2f1f0!}Q%32Hx!uD$3!s+$0Q2sQ1<fXf0O1!s8%!t7+S2veQ2vg01<M!#B,6fWfT!#>i'1BfWO1!#Fe,3g01=c!s^8XfU!s^,rQ1sg01?9S2wfX!y{%h!sd$@S!sd8YfV!#Br+1AjfYO1!sY'CI!sY8ZfW!t?4D_S2xfZ!t?%!u+0F7!sk8[fX!tF-GPf[!xJ$HjS2y!#IC13O!y^$g01IG!sr8\fY!t_,Cf\!sC/!s^$J]!s^8]fZ!u?4L3S2zf]!u?%!sk0MK!sk8^f[!u?-Ndf^O1Q2y!#J+1!u:,PA!sm8_f\O!#I&-1Q[S2{f_!tW%dQ!s2%Q2;!#A[%S9!sm8`f]!sm1TPS2|f`!sm%WQ!s2%g01UjS2}!s>%!sv$WF!sv8af^O!#KV%Q2TfaO1!sT$X^!sT8bf_O!#J+'}fbO1Q2Tfb!zE'2g01Z4!s`8cf`!u-1[JS2~fc!uu+!s2$Q2<!t}&\i!sm8dfa!sm1^?S30fd!sm'!s2%!sm,_X!sm8efb!sm1`nS31fe!sm+!s2$!#MP,:O1O2S32O2O2Q!#OE8fffc!vi,6Q1uffO1!#6B$!#O17fgfd!tT-Q29Q1ufgO1O1S33!tW&3!uB&Q!#Nb8fhfe!wX,!tC$hO1O1!ss&h!tO&!{c$Q1t!s:-!v=$bL!s{8iff!v=1cbQ1ufi!ti%4!ti&4Q!v-%g01e!tk9jfg!sn1fVS35fj!zk'!s2%Q1L!sm&gn!#A1/l!#A1&fkg01i;g01iV!sH;O8!#Jj$jaQ1M!s?$pfk!tL$g01kl!s;6m5!s;6n>!s;$!#PC'!#9^%1SQ1ufkO1O6g01oI!s`&2zp!s>'4!#;A$O2fOO3O9g020R!sq&a!sf%!#IT,2]!#I6'36O2S37g021TS38Q!s%'g0223S39!sK%:O1S3;O1S3<Q2T!t?$5g02!#>3'l!}n%234S3=!#=Y+l!|m+!s2$Q2SO2Q!s[1O3!s7,m!zl%QQ!sj/n!sj-n!sj+!#@2;sQ2OfrQ2PO5S3>!#@52f!#@$8r!#@$<q!#@$5qO!#@$Au!#@$8S3?!#@',1!sw,o!v]'XS3@g0249S3Ag025AS3BQ1Mfqg026GS3Cfrg027KS3!#UH$iQ1s!xL$!s0&2sp!s1%!#eG'!s5'j!s51l!s51n!s51!#@m$!s6,!|j+!s6&C!s612Tf!sS$mQ1sO1!#Ke&!s$/g027hS3E!s0$8oS3FQ2w!s[%z!s,%x!s,$!#3%$p!w:$4g02:4S3GO4S3HO3S3Ig02;8g02<@S3JQ!zl-!s%m<O1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gQ36Q3<Q!ugB!sR$hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO4S3rQ2iQ!z&$=HS3sQ2pg02?0S3tQ3qg02?bS3uQ2!u_$vO4S3wQ2mQ3AO1O3S3xg02@jS3y!zb$Q37Q!~~%!x@$!s,$f4g02B4S3z!y?-1s!#AK%!|Z%f0O3i241z!|%$4S3{Q1Ig02BRS3|!sM$mg02BnS3}O1g02CZS3~Q!s3&D:S40Q1sf1O2S4!s8$XS42!zH$g02E6S43g02EZS44!s;'FES45g02FdS46Q46g02GDS47g02GdS48Q1sg02HOS49!tz$3O2S4:g02I2Q4:!zW$IYS4;O7g02J9Q!t$&Q47O2S4<g02J[f0f2g02KMS4=Q2Qg02>PS4>O2S4?Q!#U~%2Kgf0f2O2Q4>O3dg02LS!t?$_f1O3O4S4@i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#J:$8!w/+f0f0O3pB1128f0Q2TfrO1O1i297__arith!se$9i2:;liafast_de!t1%:S4AQ2?!x&+!#?z$gQ1Hg02M2!|@$O2O2S4BO2S4Cg02MRS4D!sW'4BQ1IQ3|p-0!t^$!s%'2iQ3}g02N5S4Eg02NaS4F!w@%OJS4GQ1sQ3KO2Q!s<$Q!s7&;O2S4H!s:1:O2S4IQ!sd'P3S4J!s1&\!t;$LO2S4K!sU'8Q39O!yD$LO3!s;'9O2S4M!#YN%4NO3g02QES4OO2!{W$}O1O3Q!z5,R1S4P!tR$!s+,g02ROS4Q!x{$f4!sA'!s6,!zf$3O2O4S4RO4!sI,!s?$!vb$Sf4!sX'O4O4f1!t//Q!t&C4O2S4T!s_$!sm0S4UQ!{z,RmS4V!zs,5Q!{k$Q47Q43!s=9!{x&SQS4W!tF$!{~$2KO2S4XQ4:!vM$T4S4Yg02T[S4Z!sW%U>S4[!wI,\!s_'jO2S4]O3S4^O4Q4;O7S4_Q2DQ46O1Q!tkVQ!t5&_O2S4`Q4Y!}^$!t$&a!t$Bg02UaS4b!tDV!t9%!#3+$2Q2JO1S4cO2S4d!tL&!sfBd!sf$X!sS&O7S4e!u}Db!u::VES4f!sB7f6O6S4g!tYB]!tY$!ve%~O2S4h!td-i!td,!vE:a!t,B:g02ViS4jg02WPS4k!s<$\Q10Q19O1O3!t<-lO8!s$%Q4<Q4@!#5R$!#5F$!#5=$!#55$i2;4__x!#B0$;i2<4__x!#Xw$<i2=4__x4!s4$=i2>4__p!#5m$>!#4821WQ1af3f0O2!#};$f!#5#%!#}Y$_!#9Q$n!#Jg'!|u%oQ1Wf4f5O!#cM$f7!s6$!vZ$!s7$Q4oQ1df4!#MW%!#D:'!s+5128!s+$;!s+$<!s+$=!s+$>f0Q1{Q2}frO1Q2|!s,$!#Bl,TfrO1f?f@fAfeO9!#7k$!#7\$O3O6O8Q2GQ3~!#pF$4pQ4p!#F`&>Q4p!~k$X3Q1MfrQ1KQ1ag02Y3S4qQ3CfsQ!#E:~!#E:Vq!#E:@Q3EO3Q!#E0$!sQ$z!s,%x!s,$!#E0$!#ID$4Q3GO4S4rQ3gO2Q36O2O1Q3<O4g02Z7Q4pf0O2!#m7%sg02ZYf0O1Q4qQ4rQ3qO2O3O2i2?2bs!yi$?O2S4seQ!#H{%Q3HQ3rO4S4teQ3@Q3AQ3IQ!#Aq+f0Q1WQ4!sN%vO2S4u!s4'qO2S4vO2!sr1wO4eg02[V!sq%O2S4wO6O6g02\7S4x!sP+2i!sH$rQ3x!#?#$yeQ4yg02]>S4z!sB$!s}$rQ4rO3S4{!sX'w!sa,!#Cf+4|O3S4}f0O4Q!t3%rQ4rQ4}O4S4~eQ4~g02^LS50!#Ll%1Eft!#oP&HQ1IO3O2S51Q!$9Q-V!sR6L!sR+!$9>/S53Q3|O2fnQ50Q!s3$fmQ1IO4!#U,%!so$!t-$!v^$Cft!zs~!zsYr!zsM!sQ$z!s,%x!~I%!zs$r!zs/54!zs$!vj1!vU$Q4qQ54Q3JQ3hO1S55!sL&3|O2O2S56eQ56eg02^gQ54ftQ2ig02_oS57!{L%`OS58O2S59g02aWS5:Q1sQ58Q1HQ3gO4Q2iQ59Q!s=,LQ55O4Q2mQ5!#7i$3S5;O3S5<eS5=Q5<Q50!ts$`Q1d!#W'1!s%~!s%N22O1!s$}S5>O1S5?O1S5@O2S5AO2S5B!v1$!#9B%!$>=&5C!vA$2sp!#y{%5>!sh%DO2S5EO2S5F!s^/Q!$;k,5GQ1d!{>,!t9%HO2S5I!sY'k!sH$j!sH0JO2S5K!sH'm!sH$l!sH0LO2S5M!sH'o!sH$n!sH0NO2S5O!sH'!$7g$!|2+!sI%PO2S5Q!u21!|E'O2S5R!s[$!#`L+!$$n$|!ut%SO2S5TO2S5U!sh1C!sh-V!sh$C!sh2}!sh%WO2S5XO2S5Y!sh02Tf!se&Z!#\K%sO1Q!sU%[O2S5\!|G$S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5cO2S5dO2S5e!{S$`Q5A!#L^/!#J[%!#JY&Q41!#HX&!#CgPQ4aQ!#Ce93O6S5fO7S5g!#C,+a!#AtB!#AB$S5h!#AE&!#@l&0O!#~{$5iQ4n!#@33>S5j!#:^$!#b63!s%%!$/K,2bO1S5k!{}5lO!$C3%5mp,1SfnO3!#@J-!v_y5f!#EyA!#LI$:!#G'%5lO2O3Q4YQ!#F&/\!#:7$n!#F,+5o!w<,!#G%@Q4j!t''@O2!#Kf&5p!wqI!wn+!#ap$1af0Q!vh+O2S5qQ1df!},'r!x$5f0Q1`!w67O4S5sQ50Q5FQ5d!s/$CQ5E!{-z!#O,EUO2!#O&/Q5fO7!{BT!{?1U!{?'!{<8f0Q1^p,2spfo!zK~!zKM:Q4YQ!y}-!yzVD!yz+!ywWf0!yo&!yl&D!#L2,!vU0X!vU8O4S5t!ya$IQ5c!s/$GQ5H!yj~!yj<`!v2$!ybld!#5{,!yb<i!#<~'fm!yf:!#Q=+2iQ3}Q4E!#]m&J!s+$KQ4IO3!s:'LQ4MO3S5uO3Q!#]+0S5v!v`,!#[]/!#\'1Sf2!#[[+S5w!s5/O4!~,~zO2S5x!#Xy,1Q17!#<k$y!#Xv'!#:z84O6S5z!ww/!tlQ!s|95O6S5{!#8]JZ!s/$\Q5yO3!#8`$!}N75p!#WXD!#WP$!yh%i2@4__p!#Wd$@S5!y%1!#4c%zf1O2f!#V`%!#|V%f!$Ua%f!#~L$!}[,2Q5@!}['S5}!#V^9>!s+$@S5~f0Q1fQ20!#B\-!zs'hfmO6!~-260!}}$KQ5bQ50Q1kQ5J!{4%Q!~'Y!wE@\!#8P0!}gMS6!#mx$WQ1Lf0!}Z4S62f0!#G2'p,3PV2O2!}X5Q5|Q!vB%k!vB2j!vB+l!vB53!vB$MQ5a!vB$mQ5L!sv&61Q!tI%l!tI+HD!tI8!xx0!~<5!~B02Q5w!#gN$!~%'!~#~!$3/&S64!wd$]!#6R'!}Y]!}>M^!}3m!}'%!}$7!uY%!},+!|UCf!xR$24!#KF-!xN&fgfk!y655!y6$OQ5`!y6$oQ5N!z-'hQ!#H%+!$UL,!#H-&4c!#Ge%66!~U&!sK+fj!#Gg~!#GgY66!#Gg&!wx;!#FtZ!uw+O2Q!#Fg:o!v;<O4S67!wL$QQ5_!wL$qQ5Pf[!}36!#=68!#s9$<O2S68!s:'!#tB'IQ5u!#Zz%!#sD8!}}1R!#q`-!#rM92Q4T!#r12!#6[`!#q|,12Q1N!~3%9!s9'OO2S6:!#Ll%!s9%4O2S6;!#743!#C,pYQ6!#8?'4g!t6F!swF9!u&b!#?$87O6!{sJ6;O3Q4j!#4e=!#4iO<!s+$=!#4u<!#o9,2f3!#E}%1VQ4of5O2Q4oQ1Vf8Q1d!#o[$4!#?%/4!#?%,!#njR!#5g+qQ2=Q2:Q27Q1v!#[W+fdfefffiO:!}E3<!}E$UQ5^!s/$RQ5T!#JG~!#JG9!#Ey%!#Q'nz!#JGB!#?@-fh!#Q0~!#Q0P!#xL,!#Q0US!#Q0c~!#Q0,S!#Q0:{!vZ=O4S6=!yc$YQ5]!s/$VQ5X!yl~!yl;!#Aa%!ylo!#@2%!yqC!#?{,fg!yq~!yqS!y:$23!y:,!yyWW!#_#+6>!y|Z!tR$!y|'WO2S6?!vh91!vh=O4S6@!yv$\Q3|!s/$ZQ5[f!#g+0!#?1:68Q4N!#>h=U!wPD!$/]D!$,$D!$'d+6>!#:,_!uc24m!#g|+3O2Q1W!#9g$!#R,$6!s6$!~I-3!wK$!#9mRf!$%Y&uO1Q2|!s,$!$%Y/uO1fBfDfhO8!x#1!#y@%!s$3!#m=-g02b7S6AQ3Cfu!#yR~!#yRWs!#yRL!sQ$z!s,%x!s,$!#yR$sO1!#yR+6BQ3fO2S6C!wW$Q6C!#hw$2!#pH/6AQ6BQ3hO2S6D!sO&D!#bL$!sO8iO2S6E!sO&E!sx>jO2S6F!sO&F!sO>kO2S6G!sO&G!sO>lO2S6H!sO&H!sO>mO2S6I!sO&I!sO>nO2S6J!sO&J!#;0$!sO8oO2S6K!sO&K!#4^$!sO8pO2S6L!sO&L!sO'!#}K$!s$3S6MeQ6Meg02c;Q6BQ2iQ57g02dDS6NQ1sO2S6OQ5:Q!s4$Q3fQ5@O4S6PQ2iQ!s@0hQ5DO4S6Q!s@4i!sZ&R!s@4j!s@&S!s@4k!s@&T!s@4l!s@&U!s@4m!s@&V!s@4nQ5SO4S6W!s@4oQ5WO4S6X!s@4p!s@&YQ2mQ6OO1S6Z!{{7S6[O2S6\eQ6\Q5!#<D-_!|9&u!|9%!s,$x!#3U$!|9$u!#T'$]Q39f0O6S6^!w{&^Q1GQ1xO1S6_O!$7Q$120S6`!t$$!t-F6]!$E+&!t#%a!t#&a!#:@%!sw'b!swO:!sr%c!sr&c!sr2d!srO;!sr%e!sr&eQ!u_1f!#{q$6gO2S6hO2!$+}$dcS6i!sz&f0!$W_%!w70g02f;S6j!sK-S6k!t3&k!t30eQ6`eQ50Q6bQ6h!t/%gMS6l!t|&!t/<heS6m!sK-S6n!t/&n!v00eQ6b!t/%dQ6gQ1sQ6l!uy&!t&9Q6m!sF-S6o!s}&o!s}3d!s}%f!#dV%6iQ6]!sy;j!sB&S6p!su&p!u}3fe!#:V,!x32g02j7S6qQ3Cfw!#:M~!#:MW!yk$!#:MH!zE7!#:D'r!}8%3S6s!vC&s!vC0!{@36qQ6r!|p-3S6t!s_&t!ws0!s_::!sZ%!$vj%6u!sZG;!sZ%v!sZ&v!to1!#8++S6weQ6weg02k<Q3Cfv!w}~!w}Yt!w}M!sQ$z!s,%x!s,$!#69$t!#?L,Q!#7`29Q6_!s=6!wu%Q23!sB6:!s=9;!sp%!#8G,2S6xeS6yQ6xQ50g02lEQ1MfvQ6rQ5:g02mMS6z!$YC$nSQ!$^k$!#eH'!$-9&S6{O3S6|Q2pO4S6}O4S6~!#Id%!#6;%7O2!s1$!$/:$6{O2Q32O2!#M~a!$1G-!#^%D!#eV136O2!$M,+!#M8N5i!uM&1af1!sn%!#T08!$15%p!#Pko!$/vK!#h=1{!$0~4;!uvZq!x:%f1!x8,!#W$8`!uv7!$uk-1aQ4!~p%gO2S70!vl&!t-%Q70!t/,O2eg02oYS71Q6rQ6|O2eQ2Qp-0g030^Q!ze$Q6}O3g031;!{,'g032?!sC-S72O4Q!sj%72O2!$nh,101eQ6~!#96$g032\!{r+2iQ57!sl%O2S73Q6}Q2mQ73O1O3S74O4S75eS76Q75g033eS77p,2fxQ1Mg0351S78Q3NQ2iQ2QQ2pQ2mQ2Q!sc%9Q2iQ1>Q58O1g036<Q3!$NH&!s;%!sM%:Q5;Q6[Q74fxQ!#5T~!#5TPv!#5T@S7;Q3E!#5U%!sR$z!s,%x!s,$!#5U$v!#5U$S7<Q3GQ2NQ2OfwQ2Pg037AS7=Q3uQ2UO1S7>!wP$8Q3J!#5T%!s4+!$bT%1S7?!s<&55!sE-;O1S7@!s7-<O1S7A!s7-KO1S7B!s7-LO1S7C!s7-MO1S7D!s7'g!s@-OO1S7E!s7'v!s@-QO1S7F!s7-RO1S7G!s7'q!s@-TO1S7H!s7-!uh$I!s7-VO1S7J!s7-WO1S7K!s7-XO1S7L!s7-YO1S7M!s7-ZO1S7N!s7-[O1S7O!s7'uQ2`!vv,uQ1L!w+0^!s40_!s40`!s40a!s40b!s40c!s40d!s40e!yf%!{^$!yb4P!yy7!s$?S7QQ2mg038JS7RO1!y>$pO1S7!#Nb&!#Oa'!#OP'!#O?'!#O-'!#Nu'!#Nd'!#NS'!#NB'!#N1'6YQ!#=X4!#;y$5?!z`%T!#=e<!sB8:!s=9;!s=9<!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=%!#VJ8!s$cS7!|~%zQ6|Q2mQ6z!#;Q$VQ2m!#<~%6zO2O1S7W!sF'Q2iQ57!s%'8!#[:$7XQ6NO2S7YQ58O2S7ZQ5:Q!s4$!s/$XQ6NQ5:!sV%!#Fd$O4Q3<O4Q3qO4Q2mQ7Z!tJ%[O9S7\Q4}Q4=Q57g039PS7]Q3~!$`d$2S7^!sz$!s9+Q!sU$O4S7_O2Q1DQ7^g03:YS7`Q1MQ!#>W$4>Q79Q7:g03;ZQ2N!#>'$g03<fQ1sQ7;O2Q74O5S7aQ2!$aw%8Q7_O3dQ4?g03=FS7bQ16f0O1Q16f1O1Q1!$]V$6f2O1f1f0!$eH&Q2tf3f2O2!s/%1O2O3S7c!#CI$!sI,!#pL$!s/$!$f,+6f3O1!sA$!%0M%S7dQ7c!sB&4O1!t$$!sB&g03=d!%GV%3f0n20!#BL&12!s-%0i2A2b!#UB$Ai2B2b!$m[$Bi2C1n!s1$CS7eQ!uR47dpB112A!s+$B!s+$CS7ff0Q1;Q2OQ1KQ2NO1S7gQ4=!uG$N!wD%!uR$!sK%!uT$Q1;Q7gO2O3dO4i2D1HpB212DS7hf4f3!u4&L!%5%-g03>HS7iQ3Cfy!#QF~!#QFWwO!#QFK!sQ$z!s,%x!s,$!#Bo$w!#il-7jg03?MS7kQ7\O1S7l!y`%VQ!%YH&Q!%YC$3@QS7mg03AYQ5;g03BaO2S7nQ7lO!z'$pO3S7oQ!%70-{!z<'p!#J_,1!w&%CdS7qQ1MfxQ7jQ7\O4!%9B1yQ2Ofx!%9B$7r!%9B,!$f'$!u/$DhS7s!u/&tO2O1g03EjS7uQ7jfxg03G1S7v!sG&wO3!%9`%!#V|$!z>$2!%:n1!xf%z!xf~!xfYx!xfM!sQ$z!s,%x!s,$!xf%x!xf0xQ!xY0!x$2|!x$'y!x$2Q!w{%yQ7x!w{7zQ2Ofy!w{&z!w{5xQ!wn%Q7uQ7xfyQ!w\:!%?J={Q2Ofz!t1&{!%?J-V!s=&!%?17!%s%$!%?10y!%?1B}!%?197|O!%X6/!yQ-|!yQ~!yQYz!yQM!sQ$z!s,%x!s,$!yQ%z!yQ0}!yQ@~!yQ'~!yQ9{Q7}!yQ7|Q2Of{!xF%80!yQ5}!yQ/}f{!yQ5!wK,}!wK~!wKY{!wKM!sQ$z!s,%x!s,$!wK%{!wK/81Q7lf1!wK51E!#>3$Q1Ep+01@!wT&82!wT9|Q81!wT7}Q2Of|!wT&3!s=+!$x|&81!wT-81f|!wT3!}w=!td$Q2Of~!t+&4!}z1~!}z=}!}z6}!}zBp+01B!}}:85!}}0!yR$!tm%!yU~!yUX}!yUM!sQ$z!s,%x!s,$!yU%}!yU06Q7lf3!yU86!yU-C!yU'7!yU8!vK&!vS$A!vS~!vSY~!vSM!sQ$z!s,%x!s,$!vS%~!vS08!|86!uq%2O!{=&!{8$9!{8+4!|>'8!|>/8!sS%!|A3!wQ57!wQ-D!wQ':!wQ<A!wQ&B!wQ~!wQX!uf$!wTL!sT+z!s0+x!s0'!w]$!s3&!w`-;!w`:B!w`&A!w`&<!w`+5!w`';!w`/;!sS%!w`0!#4y@D!t0&C!t0&=!#4|/!s@,!#5#6!tp$!#5&4!s='!#5,BFf1O2S8>!#506!%X:-0!ym39!ym$8>O3S8@!yd<D!yd&E!yd~!yd\C!ydPC!yd+C!yd+C!yd/C!yd0A!yd:E!xZ&D!xZ&B!xZ+8!yd'A!yd/A!sS%!yd1!w%/E!w%&F!w%~!w%\D!w%PD!w%+D!w%+D!w%/D!w%0C!w%:F!w%&E!w%&D!w%+9!w%'C!w%/!z`&!w%-!}eAH!t-&G!t-&E!}e4G!}e@F!}e9F!}eFJ!#?l:F!#?l0!y3'G!y3&H!y3~!y3\F!y3PF!y3+F!y3+F!y3/F!y30G!y3:I!x'&H!x'&H!x'+<!%?l'!sN%!vP~!vP[G!vPPG!vP+G!vP+G!vP/G!vP0I!{z/I!vB%!{z0!vi3J!vi&I!vi&J!vi+=!{S$UO1S8K!sH,O3S8Lf0!$6u%!su%!s[3!wF+J!wF~!wF\H!wFPH!wF+H!wF+H!wF/H!wF0MQ7>!wF+M!vU&mQ7RO1O3S8N!wN<K!wN&J!wN&O!vq+>Q!wF%!s@%!#3>&ef0O1Q8LQ7eQ!#d?'VQ8K!#d7&U!#d72V!#d7'8K!#d7%!#d2$!#>N&F!sM$UQ!&\E%;!sj$dO3S8PQ8KO3Q3zQ1<Q8KQ1<!u75M!u7&!&>p$S8Q!u7+@f0!s?,O3i2E1b!yV$ES8Rf1Q2Vf0O6!sx5L!sx&K!sx&S!sx+?!#7I%!s@%O3g03H4S8T!#8>=N!ss&M!ss&U!#8>3M!#8>?LO1O1S8V!#8A4LO1O2S8W!#8DAP!#C'$X!#8G6Y!#8G&f@Q5!|d+!v`-!tq&!&Bl7@Q2ZO2!tx,K!tx%Z!tx5!&B\4AQ2_O2Q!&A~0AQ2dO2Q!&AX$!uI61EfB!#KV,O!#:m:[f0g03HNS8\!ty+!%Py$2Y!y{'5Q2Y!y{&]Q2geS8^O2S8_!#3M/M!#3M~!#3MZK!#3MOK!#3M'K!#3M'K!#3M-K!#3M/`g03HlS8aQ7QQ8^O2O2O1Q8Zf<Q8^O1S8b!~E$<Q8ZO2S8cO6!wb&8_Q8ZO3S8dQ!w<+A!w<'^!w<-^!w<&e!w<%fO2S8g!w<0N!w<~!w<\L!w<PL!w<+L!w<+L!w</L!w<-Q!w4&f!w4&2af=Q8fO1!w1&2aO2!w-,g!|C%!w'+B!w''c!w'-c!w'&h!w'%iO2S8j!w'0O!w'~!w'\M!w'PM!w'+M!w'+M!w'/M!w'6i!w''ef>Q8i!w',e!w'/jQ2eO3Q!%]p-CQ2!{Y$k!#5G+N!#5G$l!#5G4!$}$$8m!#5J/D!#5J+S8n!s>0!#5M&S8oO2S8!#t\%S8q!#5V2E!#5V,R!#5V4S8rO2!#;u&l!sZ$DQ1<!#i:$!ti%!&K;%!#;N$!~''lO2Q8kf2O6Q50Q8qQ8rQ8m!s2$nQ8of2f1O4i2F2_H!s_$F!tf%f=f1g03J0S8sf1Q2oQ2oQ4?f0O5O2i2G2Hr!sU$G!s+$1O4O4i2H3A2!%5L$Hi2I3A21!s3$Ii2J3A1!$Bi$J!sQ%K3Hms!s7$K!#>p$i2L4__rc!s4$L!s|$Ki2M4Hinv!s4$!&vS$2n211100001012!s/$0!#Dh$Di2N3Hf!te%N!sSEO2H!&R<$O!sRC!#<6%!sL&0!sL-!$#s$i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hfb!s3$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc0!s4$Ui2V3Hs!v$%V!#Q%5!&4l0V!&4S+!&3L-ei2W2H!x{%W!$%6$dQ!&3X$!&6$$!%i5+!&+Y%Q3sQ4>Q3tQ3qQ3vO4S8tQ!$+a&3S8uQ!&+=?Q!&+8/3{Q4AQ4CQ!%~n4!sL$!%?:q!$t/,2SO2S8v!$t2&8w!$ptC!%y=,l!$prDQ1sQ1df0!t7&xQ!%sG-2O2!%C7$!%rz7!&''-f2f@!$Kd1!%r7$4seQ!%mu/!wL,f0Q1dQ4vQ4u!%m_18tO4eQ!%mR$Q!%mM68uO3O4S8yeQ8yQ!%mH$!%m;'8tQ4|O3S8z!%m$28zO4S8{eQ8{Q!%fw'5BQ5eQ!%VW/!%Ow,!%D{-!%Ak-!%;g-!%7M-!%,:-!$~X-!$wc>!yYY!xy-!$z8DQ1sQ8xQ!$yo0!x+%uO1f5O!%Ce/!$tb<!$m/%Q!$iO%!$X@$76Q75Q!$Nh+Q!$Nc-4>Q!$Nc+8|Q!$N?0!$LE$!$Kw2Q!$Kr%WO1S8}Q!$FT+!$Kr+!$Ke4!$K]'!$KU'!$KM'!$KE'!$K=4!$K54!$K,'!$J}4!$Ju'!$Jm'!$Je'!$J]'!$JU'!$JM'!$JE'!$J=+JQ3\!uA+3JQ3]O1Q!$HeU8~!#SB&Q7SQ7UQ7VQ!$=Z,7[O9S90Q8zQ4=Q!$<?3!s@$O4S91!$<?&Q!$<:1!wv%!$;r/91!$;r$Q!$7~<Q7iQ7jQ7kQ90O1S92!$5?7Q7mQ7nQ9!$#w$2pO3S93Q!$4o3Q!$4j,90!#^&'!$4V7Q7s!tA&4!$%6'jfxQ7v!s=&5!$4GI7xQ!u+093Q!$1V?!tg/!$1B7!t_-xfyQ!tW:!#;d5!$1-0X!$1-+!$0#:7}!u15!$,6>!u1-!$+z8!u1-}f{!u15!tF&81Q92!$&E,93Q!$&$?!tF/!$%l7!tF,81f|!tF3!vI6!$%U0X!$%U+!$$K486Q92!#}k,93Q!#}N?88!t~0!#zT7!t~-!#zT%!u%3!t:,!#z7>8;!t:0!#w-7!t:-!#w-%!t:0!v;7!#vl/Xp!#vl-!#uY493Q!#uE?8A!tr0!#r<7!tr-!#r<%!tr1!#r<08C!sx0!#o37!sx-!#o3%!sx-!uj7E!uj4!#nq'!#ma<8G!tX0!#jX48I!tX/!#gi%!tX0!s`%!#gO2WO1S96p!#gO-97!#gOD8MQ8}!#X+$!#dK1!#d1/!t$%!#d1697!#d1/XQ96!#d1&W!#d12X!#d1'96!#d1=W!#d1,W!#Tq$98Q96!#d1'96Q!#c@$X!#c@,!#b~0!wV$!#b~&Q!#by4!#b_0!sT$!#b_'!#aFF!sX$!#aF'8[f0!#W2%!#^z'8`Q8aQ8~!#\--Q8bQ8cO6Q8d!#S\/A!#S\$99Q!#ch&8WQ!#S;-B!#a_6B!#a_4S9:!#S22C!$#K$!#d#1S9;!#S%+V!#S%7M!#S%6VO2Q99!w=$50Q9:Q9;!tz$!$p;>!%kU>!s<3!s6,!&I1'!%UEi8vQ!&DU-!%S\`XQ4jQ!#MO'!%R%+f!%>vI!%>d'WQ2Sf0!#Lx$!#P{$f3!#Lx4!s+$>f0Q8p!#Wf+f2fN!|O&!#H$%pB0!#gS'f;f1Q!#W6$!'%8$!'%S-nO3O3!#WL-!tc$!#WF,!sv$J!s0+!#Vv%!s+$!#Vn%!s+$M!#UeGN!sLH!#VYc!tl$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!#U~DX!#U~9!s/$Wf0O1n200212E!tR%2!t[$!s'$i2X2b!tZ%X!s+$Ei2Y4C18!s:%Yi2Z5Vwr!&Vy%Zi2[3Vti!s3$[i2\6Vinlen!s6$\i2]3Va!sC%]i2^3Vn!s3%^i2_3Vhw!s3$_i2`3Vi!&V|$`i2a3V!#[u%ai2b3Vsl!s3$bi2c5Vlo!#Yg%ci2d4V!#YL&di2e7Vhshif!&XS$ei2f6Vhmas!sU%fi2g3Vh!sq%gi2h3Vh!sa%hi2i6Vw!sP+ii2j3Vp!sP%ji2k4Vwsz!s4$ki2l3Vw!sA%li2m3Vw!sk%mi2n2M!wq%ni2o3MS!vN%oi2p3_H!xq%pi2q3Hg!#]M$q!yF+0!yF>F!yF7!sL/i2r2H!&^s$r!z@?!#_^$s4UIN!yz%si2t4UPV!#R:$ti2u4UHD!s4%ui2v4UST!%H:$vi2w4UST!#`p$wi2x3US!s3%xi2y3US!sN%y!$S4=D!#;c&N!#;c,NO2dO3Q1<ef!#BM$!{&/!',#0!$9~$8PQ1<eQ98Q1<e!$|C0f!$:}41Ef0Q8]!#u3&f!$;%5!s~&!sY/1Q8e!#:I31Q8h!#u&5!#Nn,!'7G-2k!#l3,k!u[%!sF%8]!s/'e!s/'hQ!'73+!#OQ%!tF&!$Q~$F!#uv8!#a4/z4Lil!xS%zi2{4Lai!s4%{i2|4Ln!s4&|i2}3L!{^&}i2~3L!z~&~i303LINpB2130i315Lstrm!s5$1i323LHD!s3$2i333LPV!s3$3i342LW!s2$4i352L!{h$35i363Lsp!s3$6i37!t|&37i382O8!s2$8i392HW!s2$9i3:2HK!s2$:i3;3HRI!s3$;i3<1s!s1$<i3=1m!s1$=i3>4reg!s?%>o").
Qed.

Definition ol_clob : list reg := 1%bv :: c_clob.

Lemma OI_hm : forall s, OI s -> 0 <= ds_hash_mask s < 2 ^ 16.
Proof using .
  intros s (HW & _). pose proof (wf_hmask _ _ _ HW). pose proof (wf_hsr _ _ _ HW). lia.
Qed.

(** the outer loop from + 0x1e0, fuel above avail_in *)
Lemma ol_loop : forall f regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word) m' s6u_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 13 = zw (ds_lookahead (setdict_outer f s))
    /\ (forall r : reg, reg_in r ol_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HINP HLFimg HUB Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HOR H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw). pose proof HOR as (O8 & O2 & O21 & O22 & O13).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x1e0 .. + 0x200 *)
  destruct (oh_entry regs m s HRI HK HOI HOR H3) as (R1 & Hms1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loop (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HIR2 as (B8 & B2 & B21 & B22 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* + 0x2ac .. fill_window *)
  destruct (oh_tail R2 m2 s1 (str + n) HRI2 HK2 B8 B2 B21 B22 B11 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6uA.SC, FillWin6uA.CSTL in HK2 |- *; dsred; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : BSI s2) by (unfold BSI; subst s2; dsred; lia).
  (* fill_window *)
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) HRI3 HK3 HW3 ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB3
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4 & HB4).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (Q8 : getr R4 8 = zw S) by (rewrite (Hfr4 8%bv eq_refl), (Hfr3 8%bv eq_refl); exact B8).
  assert (Q21 : getr R4 22 = zw 31) by (rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B21).
  assert (Q22 : getr R4 23 = zw 2) by (rewrite (Hfr4 23%bv eq_refl), (Hfr3 23%bv eq_refl); exact B22).
  (* + 0x2bc *)
  destruct (oh_check R4 m4 s3 HRI4 HK4 HW4 Q8 A2 Q21 Q22) as (R5 & Hms5 & A13 & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (Ss2 : ds_strstart s2 = str + n) by reflexivity.
  assert (Bs2 : ds_block_start s2 = ds_block_start s) by exact E15.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1. rewrite Ss2, Bs2 in C2.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3).
  { unfold OI. split; [exact HW4|]. split; [exact C3|]. unfold BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                            else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m4 s6u_rom)).
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
  assert (Hfr : forall r : reg, reg_in r ol_clob = false -> getr R5 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr5 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr4 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  - (* loop again *)
    assert (HOR3 : OREGS R5 s3).
    { unfold OREGS. rewrite (Hfr5 8%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr5 22%bv eq_refl), (Hfr5 23%bv eq_refl).
      split; [exact Q8|]. split; [exact A2|]. split; [exact Q21|]. split; [exact Q22 | exact A13]. }
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f).
    { rewrite Nat2Z.inj_succ in Hf. lia. }
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HOR3 L3 Hf3) as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & Hfr6).
    exists R6, m6. split; [eapply msteps_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    intros r Hr. rewrite (Hfr6 r Hr). exact (Hfr r Hr).
  - (* done: the final stores *)
    rewrite (sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A13 | exact Hfr].
Qed.

Definition sd_clob : list reg := 1%bv :: 22%bv :: 23%bv :: c_clob.

(** + 0x1c8 (a0 = s) .. + 0x2c4: fill_window, then the outer loop *)
Theorem sd_loops : forall regs,
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  ds_lookahead ds = 0 -> BSI ds ->
  ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62 ->
  0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word) m' s6u_rom)
    /\ SRI m' (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ getr R 13 = zw (ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
    /\ (forall r : reg, reg_in r sd_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HINP HLFimg HROM HUB Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs O8 O2 O10 L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6uA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  assert (HK0 : SC ds).
  { pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W0.
    unfold SetDict6uA.SC, FillWin6uA.CSTL. split; [exact (wf_wl _ _ _ W0)|]. split; [exact (wf_pl _ _ _ W0)|].
    split; [exact (wf_hl _ _ _ W0)|]. repeat split; reflexivity. }
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  (* the jal *)
  assert (J : exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                          (mkst R ((waddr! AddrU.f_fill_window) : word) mem s6u_rom)
                /\ getr R 1 = ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word)
                /\ (forall r : reg, reg_in r [1]%bv = false -> getr R r = getr regs r)).
  { prep HRI0.
    run_open SP0 3%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) (@nil Z)
        (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. symex_reg HR (1%bv : reg) as A1.
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity | fr_weak Hfr]. }
  destruct J as (R0 & Hms0 & A1 & Hfr0).
  destruct (sd_fw R0 mem ds ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word) HRI0 HK0 HW0 ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr0 2%bv eq_refl); exact O2)
              ltac:(rewrite (Hfr0 10%bv eq_refl); exact O10))
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1).
  set (s1 := fill_window ds) in *.
  assert (B8 : getr R1 8 = zw S) by (rewrite (Hfr1 8%bv eq_refl), (Hfr0 8%bv eq_refl); exact O8).
  destruct (first_check R1 m1 s1 HRI1 HK1 HW1 B8 A2) as (R2 & Hms2 & A13 & A2122 & Hfr2).
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                            else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m1 s6u_rom)).
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
  assert (Hfr : forall r : reg, reg_in r sd_clob = false -> getr R2 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr0 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (A2122 L3) as (A21 & A22).
    assert (HOR1 : OREGS R2 s1).
    { unfold OREGS. rewrite (Hfr2 8%bv eq_refl), (Hfr2 2%bv eq_refl).
      split; [exact B8|]. split; [exact A2|]. split; [exact A21|]. split; [exact A22 | exact A13]. }
    assert (HOI1 : OI s1).
    { unfold OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loop (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m1 s1 HRI1 HK1 HOI1 HOR1 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & Hfr3).
    exists R3, m3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|]. split; [exact A3|].
    intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)). exact (Hfr r Hr).
  - rewrite (sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m1. split; [exact Hms|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|].
    split; [lia|]. split; [exact A13 | exact Hfr].
Qed.

End SDC.
End FXG.
