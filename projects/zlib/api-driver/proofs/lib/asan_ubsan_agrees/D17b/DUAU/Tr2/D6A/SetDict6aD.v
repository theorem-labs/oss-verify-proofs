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
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aAfw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import SetDict6aB.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SetDict6aD () := KReplay.lz_vm "#%[nC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C<!t4Z4D17b4DUAU3Tr23D6A:SetDict6aA3SRI!t$y2SC!v7mFillWinModel5fw_wf00C!w=x9ds_w_size!t-y<ds_hash!t1$!yr25Logic2eq00C8!tK[PropExec4getrK!{FD!|[>1Z!|T/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC=div!sC=pow!to_8DSLayout6p_strm!uc`!{H'em5fp_sp!}Kn6Segs6a8s6a_segs!~No!u,&6aA6FW_STK!{983and00!wO<2le!vZj4fp_S!{8@1!x`h8dsl_SIZE!u-nW!v>>t!u+ip_windo!|[>mul!{,nPV!|nkprev!tgnHD!tgkhead!tgj7f!#3Nd8Z!xZ'z!z`q5fp_IN!tih5zp_in!#<Mk6ZIface7arr_lenI!~\?!#>sy8cs_input!t,y7ds!y/%!#B-w6wf_wsr!y>nwf!tx}hsr!t'y5wf_ni!x/y:cs_next!{]o!u34a!u3z;cs_avail!u4|8wf_inle!t,]4D17b3D6U!#?w'uA5ub_S8!#;1;6modulo!tAu1!syp8ub!~Z$!s|y8!s|p6ub_hd2!sztpv!szuinp!#5Hi3zs!#B}_6MemRel9!s7$_out!#U@yLFFC!#Hk7notK!#X3B2!#Qa9x00I!ur[4LibA5ExecF7mstepsF!#RWgmkst!#MUt7s6a_rom!#[V;4bool!#LT=3leb!#7Hx<ds_lookahead!yTy6sslots!t'xC3TSL!t$xB5SREGS!u+y5K!t&}3LSL!#JtmmapS!#4Qe6mapped!#[>@;bv_unsigne!zJz7SHW_!#c>q!#8k&aA3SHW!t$n8RtCellsA9rt_c!s0$!t+j5AUB218Ck6aStmt<ck_tabs_shz0C;!t1h7ShadowA4!szv3shz!syj6StackA8stk!ut%!y/nDeflKitA6a4rwin!z2y9am_bound!#`&y4FWAM!x-k!#Ts$A8amem_rng!s~r:HIGHMEM_LO!#6Zx<frame_aparts!#@e8or!#V$n!#Ng2ws!t&~l!#?Ix9ds!#ar&!u2x!#W'$z!u3y>!u3+!#r7q!wD3p!wDz7ds!#d0$!#T,{wmask!yQ~_!t-$!#GA;sub!w\}h!|~~h!x`~head!x`}h!x`}!#{&'!t1q!u8/9!xF$hif!#eIy=!#}='!t2q!#5J2ins!}+}inser!v?z;!#hb$star!v=z7wf_look!}s}sl!t&}m!xFz>ds_match_!wA~5wf_ih!u7y8!zW%_h!#7;}w!~s~igh_wate!#nE}t!#l8}tota!#l8|7wf_wrap!u6y7ds!t+%!#}Rf=dsl!#^t,!#I~65proj!$+_h;dsl_scalars!swm!#FS$A!swh9dsl_prev!sunheadA!#~rg;z!v^j!sw'9zsl!#}J%!#^Wd4cell!#jb;3nat!$;P3!sE21!#RJx7slot168!t+~176C4!#IN%9micromega9SatDivModCZ_mod_nonneg!s,&!sWCdiv!sW2!#JX:>pow_pos!sN&I!$?U<!#k_<:pow!sf&K!$B/:1!#le;:comparison!t2>7!sL%e!xt<4list01I!v85:ZM!s1';!s|%!x/$!$Jx=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr03!sIE1!t?D3Op2!spG!#3e<!va%!vAG3!wl<8B!sJ&C!z]@CZ!sT$Checker_soundK!#v,@1!sxA=!sx0C!zq<4find!vDE7!#e5yhide!t%y6hidden!#3^;8leb_spec!|Q<8BoolSpec!$UYo;!tq&F6aK9fwf_fact!#=0\!#~I,3!#gym!#n%%9s!s-$_of!uxn9CalleeF6a<win_shad_rn!#98,5Lists7ListDef6Forall02I!#?U^!$R1$8sidecond00C!stgc_deno!#A?_9!sr%Tac3mkEC!#@z;app!#;IA2!tUi6NoVals!$1Zjfam!v=jF0'K!xqo5!st_!$Xr,4expr0:!stp3!stp2!stp1!wLp1!#;-A2K!$iY?5Instr;branch_!sx$2!tnp3!stf6region01!uBT5!#6vn!#7{$Sym6sh0_rd!#Fe?!#B@I5!$9,d3rdnC!z_i2ed!$<?C1!$pB:?!s<26BvBase=bytes_le_to_Z!#X=78eq_ind_r!vp@3!#DxE6!#Lv<add_0_r!#6Kh=symex_read_le!xYI1!$IH<of_nat!sF<9mod_small!#E_5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!xL9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#F:;3na!#Od8!#Rr:2!xrD5Psatz06!sOK!sxL5!sOK7!uFN!#PuE5!#EHB1!#DRe9scs!#DSn=!tj%_o!|2$!#Yl73and!u2a!t=,7pins_ok!#Vf<prod!$KQ]!#?G60K!t<A1!#8|jvv!vDi8vb_goal!#thl;Lmatch!$#Z%b_range!t+x2wb!u+yp!u+~l2pb!xsj3vf!|:j8f!xt'!}1irg!su$I!#EVl!#e<=div_mo!$}f<=mod_pos!$Ad$!sMAneg!sM25!#;&$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#8JM3!#9GJ4!#8s=3Pol!%'&A!#CWF7!#jw75False!#W'g7flat_ok!#V8<snd!t6f6sok!t5@fst!#H$J>Riscv!sE+8store_ok!|Gi>!#FZ$!s{'!wG3Peano2l!#o>54Znat5Nat2Z6inj_le!#BcA7!#F,%!#G?<to_na!#>9i8!~o&!#acg6acc_in!sqg<rng_acc_litZ!#BUD4!v+_7!v+%F7accs!yHb!sr'8run_acc!$_JxB4sdCA!xpi;entry!%?>$!}?<6length!v8g<!|X$F!#nN%!#3Jd9sym!%AL%1!#]%o;!#;kfs!v|$00K!srm1I!vSp!#8~f3ru!%'0>N00!$bD@5bv_eq!#:Wfreg!}yc!w5+_reg!#BVi6reg!#5p^!#CK0changed!stjsr_pins!vQf5sr_i!#>Vginv!x4i4s_pc!snf9mem!#Syd!vF+_log!#ck[7CatExec6wbytes!#bYRZ_to_le_!sc&!#Dx56!#bY$!$0M9x!$55yA9SRI_frame!v9dD!#:N$_!ub1!u+x;cell_wo_spp!t0xD<!t0-0!u;~_ws!u;$!#h\:tra!#3,g6sr_get".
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
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 184 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma cell_wo_spp0 : forall (m : word -> option byte) (sp c : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 184 <= 2 ^ 64 -> length bs = 8%nat ->
  (8 <=? c) && (c + 8 <=? 184) = true ->
  cell s6a_segs (wbytes m (zw sp) bs) (sp + c) 8 v.
Proof using .
  intros m sp c v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

End FXG.

Local Ltac frame_towerD H0 H1 :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (SetDict6aA.cell_ws_spp m s c v); [exact H0 | exact H1 | reflexivity])
      else (apply (SetDict6aA.cell_wo_spp m s c d v bs);
            [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity])
  | |- cell _ (wbytes ?m (zw ?s) ?bs) (?s + ?c) 8 ?v =>
      apply (cell_wo_spp0 m s c v bs); [frame_towerD H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity]
  | _ => assumption
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SDD.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRimg : forall x, sp <= x < sp + 184 -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 184.
Hypothesis HFRb : sp + 288 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 184.
Hypothesis H160 : cell s6a_segs mem (sp + 160) 8 strm.
Hypothesis H168 : cell s6a_segs mem (sp + 168) 8 S.
Hypothesis H176 : cell s6a_segs mem (sp + 176) 8 (S + 172).
Hypothesis HFRm : mapped mem sp 184.

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI ds).
Local Abbreviation IINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation TSL := (SetDict6aC.TSL p).
Local Abbreviation KREGS := (SetDict6aC.KREGS S).
Local Abbreviation LSL := (SetDict6aC.LSL S).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation sd_fw :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aAfw.sd_fw mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB
     HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).
Local Abbreviation oh_entryA :=
  (SetDict6aC.oh_entryA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation oh_exitA :=
  (SetDict6aC.oh_exitA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation oh_checkA :=
  (SetDict6aC.oh_checkA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation frame_aparts :=
  (SetDict6aC.frame_aparts mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation slot168 :=
  (SetDict6aC.slot168 mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).
Local Abbreviation slot176 :=
  (SetDict6aC.slot176 mem S sp p zp ds ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg
     HFRap HFRb HFR H160 H168 H176).

Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
Local Ltac reg_goalD HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
             repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
             Z.div_mod_to_equations; lia) ].

Local Ltac sc_close :=
  lazymatch goal with
  | |- acc_in _ _ => symexF_acc
  | _ =>
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia
        | fwa_lia ]
  end.

Local Ltac runD s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac prepD m s HRI :=
  open_fw; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0;
  assert (MF : mapped m sp 184) by (intros x Hx; apply Hgr, HFRm, Hx);
  unfold mapped, dsl_SIZE in MS, MF;
  let SH := fresh "SH" in pose proof (SHW_SRI m s HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _); unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  clear RTC TB SSW SSP SSH SSZ;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let AMS := fresh "AMS" in
  pose proof HAM as (AMS & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS;
  let FA := fresh "FA" in pose proof frame_aparts as FA.

Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

Lemma first_checkA : forall regs m s,
  SRI m s -> SC s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x438)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x780)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' s /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4
    /\ (3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp R /\ KREGS R /\ sslots m' LSL).
Proof using AMEMCPY AMEMSET H160 H168 H176 HAM HD2 HF HFR HFRap HFRb HFRimg HFRm HFW HINP HLFimg HROM HSHW HUB HUBT PV2 RBUF ROM_local.
  ltac2:(KReplay.run1z (kr_t_SetDict6aD ()) [] "#<3np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1Bg003ng005TS1Cp,3memp,1Sp,2spp,1pp,2zpp,2dsp,3ROMf1f0O9g006n!s<$f1O2g008Gg009eS1D!s<$O1g00;ES1E!s5&f2O3g00<hS1F!tj%=BS1Gf5g00>IS1HQ!ut$>lS1I!ub/Jg00?JS1Kg00?fS1LQ15Q1JO2dO3S1M!tJ$@IS1N!u#$O1O3Q!t/$Q1Gf6Q!s}$Q!sx&1Q!w+%OO1S1PO1S1QQ1KQ!sy&Q!sy&RO2Q1N!sZ'!s%M1!s%O!uS&SO1S1T!s2%UO1!s$QS1V!s,%WO1S1X!uo/7!uo-1!to-!tE&YO1S1ZO1S1[O1S1\!u|-\!u|$!uy$g00ASS1]p,1S!v,-1Q1P!tQ,^O2S1_O1S1`!tO/8!w@4!tB$aO1S1bO1S1c!tB-c!tB,Q1]g00B0S1dQ1_g00BMS1eQ1J!uA'!u8&fO2S1gO2S1hQ1WO2S1iO1S1j!tR/9!u{11Q!|F%kO1S1lO1S1m!tR-m!tR0Q1dg00BjS1np,1pO1Q!t;%o!t;&pO1S1q!t;/:!t;-!}P$r!t'-r!t'2!s{+rO2S1sO1S1t!ss/;!v\1!u$$uO1S1v!s{-v!zn&w!s~'!wn5!xi%!{Z$xO1S1y!w~,zO2S1{O1S1|!}N$D6g00ECS1}!{`:1!s~1!s%/[!zV3~O!zk520!|a=1Q1~O1S2!s\62!t]<!sT73g00F^S24!#4vBHFWO<g00H;S25g00HVS26Q24!#3K$2Q26!s0$Q!z:,UO1S27O2S28O2S29O2g00I2Q1}Q20Q22Q23Q!tFJQ25Q26g00J>S2:p,1SO2S2;Q26!x4&g00J\S2<O2S2=Q28O2!t<$Kj!t<Zg00M6S2>Q2:g00MRS2?!z@%!u`$Q1]Q!s7'g00N`S2@!ul$!#7p&O2S2AO2S2B!tZ$S2C!t]$O=!us]!tX%PJS2D!tX'S2E!t['!s:&Q!tD%F!ux,QV!tAcRcS2G!tA,H!tA'!s:&Q!uq&E!uq-IO2S2J!tS,So!tS`!~]+O2S2K!tN&!s:'g00U>S2LO2!t>,VL!ukcWYS2M!sI$!tD%NQ2>!ul$!s;'g00XdS2Og00Z<S2Pg00ZZS2Qg00\9S2R!v+'!sd$!zl$T!tn,]W!yA,!vX,!s,$g00_4!u4WS2UO4!u9&!~_0;O1S2VO1S2WO1S2XO1S2Y!zi1Z!s[$!t`,!#3F62X!#39&[O1S2\O1S2]O1S2^O1S2_O2S2`!uS$`A!uS<Q!tr23!sH/O2S2a!s@$E!tW1!t0%bO1S2cO2S2d!t5$a^S2e!t8C!x<&c:S2fQ!w[-S2g!sk$d[S2h!t}H!sn$f7S2i!sn1jO2Q2>Q2j!#5O,:O1S2kO2S2lO2S2m!t9$gYS2n!t~E1]Q2gQ!s}%S!s_$i8!xh%!xc+3HUBO4Q1FQ!z5$jKS2o!#:h$rO2S2pQ2:O3g00jk!s_92>Q!#6B&g00l>!sL>!}0-g00mT!tX>Q2o!#==12q!tX'nj!s_B!#3S'1JO2S2r!s_&10>!s_CD!s_0s!s_'1R!uL:NfLQ!#I'HNfMO9Q25g012fS2t!}K/fO!t,0fN!sP'41S2ug015>!t'3dsO4S2v!tH%fOO3Q25Q1=g016XS2wQ1FQ1A!sD&0O1g0171S2xQ1@O1S2yO3O1S2zQ!sP'fQf1O1Q!s?%!#K`$i201xpB1120!u9&OO1!#3x$17SS2{Q1>Q1>Q2{Q1BQ1B!u$%7mS2|Q1}p,3RNGg019;S2}p,2fxfSQ1HQ1<!#AY6!#@n'1!#3/0!s5%uO1S2!#@b%S30O1S3!#?b3!sD'2Q1KO3S33fRg01:BS34O5Q!tQ'1g01;\S3!vJ&<<S36Q1fg01<YS37fQO1O2!tu7!ti7!tS=8!tS&9!sqC!s/-30O!sv<:!sv&;n010!s#$20000f0Q34O5!#3\$!zEI0fQ!ys'><S3<!sP$f0g01?YS3=!}U&3S3>!sz$!#G7&1!#G7&J!tX&?O2Q!#OY,S3@!sV9Q!sV&AO2Q1XO3S3B!sO9v!sO&CO2Q1|O3S3D!sO9!vi%TO1S3EO1S3F!s_&GO2Q1jO3S3H!s_<!s\$I!sW&JO2S3KQ1NQ!xg&1!|T&!s`4f!sX&LO2S3MQ1GfSQ3LO2!sV;I!#LX$3N!s^&OO2S3P!s^&O!s^%6Q1f!tG'2!wW%A3S3Q!x,+f!t,%g01BOS3Rp,1Sf2O2Q!wz'1g01CkS3Sp,1S!wJ%TO2O2S3U!}w%O2!s$5i212m'pB0121O2i221R!s3$2O2f0Q!#4D1Q!#4D0P!yO$Q2uQ!#3~'R!#3~&Q!#3R-T!#3R3!#3M/R!#3M$!sr3S!sr8U!srAS!v\%!#4:5Q!#45,!~]+WQ33fVQ!~q1Q!~l$Q3!wX'U!sz$39Q!|}hU!vT%!|^%!|4%!{i%!{F%!zk/!zK+U!zK3!z3%W!z34!yk%W!yk4!u9&!xw>!xq'!xl/!wS-U!wS8X!wSAV!{1&!s]3Y!s]AWO1!x0M[Q33fZ!x0BY!x0pY!x0VY!x09[!x0:[!x04Y!x0W!w>2[!w>AZO1g01EE!#J=/1]!#H~/2~O1S3VO1S3W!#:%$X!sI31xO1S3YO1S3ZO1S3[O1S3\Q1IQ2!s1$]O2O2S3^!#K=Gg01FTS3_!sS,Q2<O3!uP$5Q26p,1Sg01G^S3`Q1<f0O2S3a!#G[$3aQ2=O2O2f4f1f2f1f!vV$i232Hx!vD$3!s+$0Q3_f\!t&+S3beQ3b!t1-2spQ3aO2S3c!s~&1]!s<%!un01Q1OO1S3dO1S3e!#=A&fO2S3g!tU$5f1p,4HFRm!tZ'!tT3!s}&3fO3S3heQ3hg01HH!zVF!vO%p,4HSHWp,3HAMp,6HLFimgp,6HFRimgf^f]f\O?g01If!#F@1!sp$2spf^O6!#9]$K@S3if_O1!s5%L^S3j!s5,NAS3kQ1}f_!vX'!|S$!s:&!#Wf'Q2A!s?2D!s?;!#UH'I!s?1!#Im'2L!#MF%P!s%$6!#S5+f1O2S3l!#LP$f2f1O2Q2TO2S3m!#K0$f!z2$ng01OUS3oQ1}fdf4f3O4!{o+!s++i244len'!|'$4i252P!s2%5!up%PhS3p!up&2spQ24!te$g01R?S3q!us23!#LY%2SO2S3rQ3qf`!u/,Q2SO3!~2;!#5\LcQ33fb!#5\Aa!#5\oa!#5\Ua!#5\8c!#5\9c!#5\3a!#5\V3ifa!zt$Q3jfb!s0&!yr$b!zy6b!zy;b!zy;b!zy;b!zy;3lQ3mQ3nQ!zH%g!zH;!z@%!z:+Q!z5%b!z50Q3q!u&23Q!y}%c!y}L!v8$c!v8/c!v86c!v8;c!v8;c!v8;c!v8Jh!v8Qc!v84c!v88d!v8H!}5MgQ33ff!}5Be!}5pe!}5Ve!}59g!}5:g!}54e!}5Xjfe!yq/f!yq6f!yq;f!yq;f!yq;f!yqJk!yqQf!yq4f!yq8g!yqJ!t}'g!v+6g!v+;g!v+;g!v+;g!v+Jl!v+Qg!v+4g!v+8h!v+F!|uMkQ33fj!|uBi!|upi!|uVi!|u9k!|u:k!|u4i!|uX!x^$i!ye6j!ye;j!ye;j!ye;j!yeJo!yeQj!ye4j!ye8k!yeH!t{'k!un;k!un;k!un;k!unJp!unQk!un4k!un8l!unD!|SMoQ33fn!|SBm!|Spm!|SVm!|S9o!|S:o!|S4m!|S]m!yO;n!yO;n!yO;n!yOJs!yOQn!yO4n!yO8o!yOF!ty'o!uS;o!uS;o!uSJt!uSQo!uS4o!uS8p!uSB!{zMsQ33fr!{zBq!{zpq!{zVq!{z9s!{z:s!{z4q!{z]q!y4;r!y4;r!y4Jw!y4Qr!y44r!y48s!y4D!tw's!u8;s!u8Jx!u8Qs!u84s!u88t!u8@!{DMwQ33fv!{DBu!{Dpu!{DVu!{D9w!{D:w!{D4u!{D]u!xq;v!xqJ{!xqQv!xq4v!xq8w!xqB!tu'w!tuJ|!tuQw!tu4w!tu8x!tu>!zfM{Q33fz!zfBy!zfpy!zfVy!zf9{!zf:{!zf4y!zf]y!xVIp+01@!xYQz!xY4z!xY8{!xY>g01SZ!#lEEp,3HD2p,3PV2!#hy$O:!uA$;!s+$6!$Fy4!$%b0!#j{&!s$,S3sO2S3t!$5<,1Q!#kO$uO1S3vO2S3wO2S3x!t1&2:!uU+O2S3y!s='BQ!sN%z!s7$E!s='F!s=&{!s7$H!s='J!s=&|!s7$K!u5+!$3q,!u:2SO1S3}O1S3!$->&40O2S41!sp%42!t%'T!s7$!sx-]Q1!$H=:!s%a2b!vm3!s$KS43O1Q1WO2!wr71!$-\,8O1S44O1S45!sk56O2!yB$O!$Hu+!v'%7O2S48!ys%S49!s,%:!s,%;!s,%<!|>$!y[$g01U:!#o<9O!#l&%VUS4=!#S&&2S4!~W$4=!{Q02!s:'D!s:6!#8u,!s:'!}I/!sN+!|3/!x4,g01WmQ24!ug,47!~W/S4?!#6-Kp+01BQ33p+01A!#64@!~n$!#67n!sw%!#6:S!tV'!#6=4!uC&!#6@6!sA&!#6C0!uH-!#6FP4>Q4?g01YG!vc%!#vXGRNG!#4h&2HF!#4m04H!sJ$9ROM_local!$=c$!#w017AMEMCPY!s0&SETp,4HUB!s,$INPp,4RBUF!#wY4p,5HFRap!#y/$b!tU$Rp,4H160!s,%8!s,$76OO!{I%ZjS4@Q26Q3t!|d,Q3gp,1SO!#>t%!sG%41!sG0!{/+!sL12F!sL1!$OG+O2!sI'J!sI2!$NO'!{='AO2g01[D!$E87+01Bf~!$An'1D!s8$O1!$I|,3g01\`!sd;C!x}%!$BW'OQ2Pg01^<S4B!sF$!y@$2A!sm$_\!sm;!tF$A!$F:+1a9!s=$!#;H%g01b^!sb;E!u&%!tQ3d:S4!tl$E!tQ$!uG1eX!st;F!u+%!tX,g!{X$FO1g01hWS4D!$L~13!w3$3g01i4!s{;!|X$D!w,,!u%$G!sL/!sg$jP!sg;H!u?%!uZ3klS4!sr$H!uZ%!st0mJ!st;I!uH%!uZ,ni!s=$O1Q4D!$M|1!uU+20L!sv;J!uE%!#AK$!$M$$21lS4!vj$J!xp%>Q!s5+Q2kO2O2g023!ug<K!uL%!sy04mS4!vh$K!sy%6Q!s5+g026MS4H!sD+!t,$7o!t,;L!uf%!$Oo%!#5+%LO1!s]$9M!s];M!u8%!$NN&!t>%MO1!sg&M!{S'2g02:i!sl;N!tt%!uR0<ES4!w]$N!vM+!s5'Q2l!uF&=j!sy;O!u6%!sy0?FS4!w`$O!sy+!s5'!sy,@e!sy;P!uH%!sy0BAS4!w`$P!sy+!s5'!#D-,;O1S4LO2S4M!#4~$!t2<Q!uY%!wM'!$T9$+01!$CI$2Q!$T19+01!sM$O!tl-Q!$T-$+01R!#@i$N!to&N!uc&Q!$Sk9+01S!u:%!$Sm'!tU'SO1O1!t#,S!td'O!}:$Q!s=1!vm$C!ua<T!uN%!vm0EA!si&!$nu$4O!u%&OQ!vX%g02Fc!sw;U!ub%!sw0HAS4!w~$U!|0+!s5'Q1J!sy&I_!$8u-p+01W!#CA'+01Vg02K2g02KM!sNAO8Q25g02L^!#Lf%W!sA,4!sA%Mo!sA<O>!sA<PM!sA'!#;^'!#>X%1S!vO&VO1O6g02Q!tJ-2zp!sD-4!#;H&ftO3O9g02RmS4Q!t$,_g02T5S4RQ!s%'g02TTS4!x>$S4TO1S4UO1S4V!~=&VO1O5g02U3!#@O~!#@O~!#@O:p+01X!ve%!u^$RQ!vH+X!$;x8yO1S4W!#Je&XO2S4YQ!vj-Q4VO1S4ZO1S4[O1S4\O1S4]p,1S!vb$VQ!vb~!vb~!vbAY!vg,!vb/Y!vb9P!v[%^!s,%_O2S4`Q4]Q1{!vA$WoS4a!$]^14bQ!$lI$2:!s7&c!#5U&sO2S4d!#Vm-S4eQ4a!#Ro,rO2S4fQ!$jH$2:!s7&g!sh'qO2S4h!sh1ig02X`S4!#yu,1gO2S4k!sm-!s7$l!s4'oO2!sj1mQ4ap!$be'4nQ2;Q!tD,pO2S4o!sX1pg02YQS4qQ1JQ27O2S4r!$bV&!ul$s!sd'7!#61$2:Q28!tF'S4t!s/'uQ4cg02Z9S4vg02ZUS4w!sz%f1O3pB0000i262HapB0126S4xQ4cQ4v!t-'8!uC-!sF$yQ!td%1fO2S4zQ!tY+1f!tY+!v/%{!tS'|!s/'}!t&&!tR%1f!tR,!tL'~!sH'l!tD050!tD&2kO2S51!tD,2k!uw,l!uw+5!s/+3!tA02k!tA454!ug1l!ug255!tI&3vO2S56!tI,3v!tI+3w!tI,7!s/'8!tI03v!tI59!tI0!sk,!tI':!tI&4LO2S5;!tI,4L!tI+4M!tI,<!s/'=!tI04L!tI5>!tI0!sk,!tI'?Q4a!$hK15@Q2HQ!}#,rO2S5A!s]+!tG$BQ4jQ1_!xp%5C!y1'_O2S5DQ!|2,h!|225Ef3g02[9S5Fg02[SS5Gg02\9S5HQ!{\&O2Q4seS5IO1S5JQ5<f6Q!s3%KQ57f9!s3&LQ52f<!s3&MQ4|f?!s3&NQ4tp-0Q2Pg02\ZS5Og02]:S5PO1g02]fS5QQ!s3&^FS5RQ2Pf1O2S5Sg02^dS5TQ2!sE%_BS5Ug02_fS5V!s;'`QS5Wg02a0S5XQ5Xg02aPS5Yg02b0S5ZQ!sQ&Q5WQ!sG$Q!sB%TS5[!sB:c8S5\!u#%ccS5]!s1%dFS5^Q2PQ3XO2S5_Q!s?$Q!s:&\O2!s1']O2O3O3g02diS5`g02ePS5aQ2PQ13O2S5bO4g02f3S5cO7g02fSS5d!tZ7f3O6S5eO7S5fQ2xQ5XO1Q!u,9Q!u$$!tQ&2:O2S5gQ5`Q5bO4Q5cO7S5hO8g02g7!se,YO2S5ig02gYf0f2Q5FQ35g02hKS5jO2S5kQ1!s9'kf0f2O2Q5jO3dg02iW!t8%f1O3O4S5li274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!|&$:i2;4__p!s4%;S5m!yI%!#E=%3^f0O2!y+%n!{4%!s3%!#7h+12:!s+$;S5pf0Q29!#=q$+01dO3i2<7__arith!tK$<i2=8__sat192!s8$=i2>!s8'0!s8$>i2?!s8&88!s8$?i2@!s8'6!s8$@i2A!s8'4!s8$Ai2B!s8'1!s8$Bi2C!s8'!t:%Ci2D!s8'3!s8$D!sb'E!s>'5!s8$E!t4'F!s>'7!s8$F!t^'G!s>'9!s8$G!u0'H!uB'!tR%H!uZ'I!s>'!tF%Ii2J!s8'!u6%Ji2K!s8'!tR%Ki2L!s8'!ul%L!wH%!#[I%S5qQ4bQ4eQ4fQ4iQ4kQ4mQ4nQ4pQ4rQ4uQ4xQ4yQ4zQ4}Q4~Q50Q51Q53Q54Q55Q56Q58Q59Q5:Q5;Q5=Q5>Q5?Q5@Q5BQ5CQ5EQ5JQ5<Q5KQ57Q5LQ52Q5MQ4|Q5NQ4t!{]$OQ5!{8$!#3Q$Q5SQ!#3=%Q5U!|=9!|T@!~8%bQ5_O3Q!}y$j6S5r!|p,!#7B$sQ10Q3uO1O3S5t!|w+u!}bJ!t4+!#3>$fO2S5vO3S5w!}p$!t=%sQ1<O3S5x!t,+yO8Q5iQ5l!wT$!y$%!z`%9!|[%!|G$6Q1]f0Q3XO2!#j|$5z!s;&1!t9&{Q4MO2S5|!|S/f0!#G:%4HFRbO2S5}!t%$<!yY%!yw%!z=%!s+$@!s+$A!s+$B!s+$C!s+$D!s>-E!sP-F!sb-G!st-H!t--I!s+$J!s+$K!s+$!z1$3g!u#&~g02jYS60Q4@Q2!#sN$6Q3tQ1W!#Sz$!#kD$!#pLR1!s%Q2\O1!s$a!#ex$Q3xO2O2S61fKO2g02l4S62Q61O1Q!uY&!#BH$!#my&O2!#_w&SQ2:O3O2S63!#Jq%O2Q62Q63O1g02mQ!#j[+]!#\U%n3S6!#Vq$!s@0Q2>!s5,!#E+$3!sJ3O3!s:0^!s^$35Q!sv2_!sv1_!sv'!#oNNe!#oN%d!#oN7f3!#o>nc!#o>Xc!x2$!#o>6e!#o><e!#o>6c!vg%!#o>N1!sg0`!xJ'W!#Qm'!#}%D2HFO9S6!#u~$308S66!wN'cQ4D!|ML!#xD-!s2+ZO1S67!{fC!s$%S68Q2cO2O3S6!wP$!tW'g031@S6:Q2cO1S6;Q4DQ6:Q68O1Q6;!sW%<!sW/Q4D!#RO$46O2Q46O3S6=!sG/p,1SQ3sO3S6>!s_0!$%0/S6?!sC1D!sC0@!sC1!#xo,3S6A!sC0!#Qt'40O3S6!yl%r!sc-!$&95S6C!wY%2YS6D!u-4E!t/$D!u-9F!sC1!u-1G!sC1!u-1H!sC0!u-2I!u-'D!u-@J!ur1]Q1d!#T/$gO2S6K!%MP$6LQ1]!yv$dQ4DQ3t!#l^+S6M!sR&NQ6K!$#J%!s@&OO3S6P!t/5!ux,!s`%Q!$$+%!t1-2B!so,!sL$Q6Q!t'/O3S6R!t$7D!t$0S!t$6F!t$4S!t$3T!t$7G!t$0U!t$6J!t$4U!t$3V!s}-p!sd041!sd31o!sd3!wR$XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6!u@$hO2S6iO2S6j!um$9Q6i!#8FOg!#8F%!$dJ$S6k!#8I-9!#80%S6l!#83Se!#83X!$d08!tx&!#83:g!#836!$d9BS6m!$$N7!vb&5Q6<Q6h!vkPk!vk&!$^@$S6nQ!vWVi!vWYi!vW<k!vW=k!vW7!$]sBS6o!vW9!vN%5Q6=Q6g!vWPo!vW&!$XD$S6p!vWWm!vWYm!vW<o!vW=o!vW7!$WwBS6q!vW9!vN%5Q6>Q6f!vWO23!vW%22!vW&r!vWV21!vWX!%[S%!vW623!vW<23!vW6!sp$!vWAs!vW9!vN%5Q6?Q6e!vWP7!vW&6!vW&t!vWW5!vWY5!vW<7!vW=7!vW75!vWDu!vW9!vN%5Q6@Q6d!vWP;!vW&:!vW&v!vWW9!vWY9!vW<;!vW=;!vW79!vWDw!vW9!vN%5Q6AQ6c!vWP?!vW&>!vW&x!vWW=!vWY=!vW<?!vW=?!vW7=!vWDy!vW9!vN%5Q6BQ6b!vWPC!vW&B!vW&z!vWWA!vWYA!vW<C!vW=C!vW7A!vWD{!vW9!vN%5Q6CQ6a!vWPG!vW&F!vW&|!vWWE!vWYE!vW<G!vW=G!vW7E!vWD}!vW9!vN%5Q6EQ6`!vWPK!vW&J!vW&~!vWWI!vWYI!vW<K!vW=K!vW7I!vWC70!vW9!vN%5Q6FQ6_!vWPO!vW&N!vW%71!vWWM!vWYM!vW<O!vW=O!vW7M!vWD!$L$8!vN&5Q6GQ6^!vWPS!vW&R!vW&3!vWWQ!vWYQ!vW<S!vW=S!vW7Q!vWD4!vW9!vN%5Q6HQ6]!vWPW!vW&!%U9$S75!vWWU!vWYU!vW<W!vW=W!vW7!%TlBS76!vW9!vN%5Q6IQ6\!vWP[!vW&!%S`$S77!vWWY!vWYY!vW<[!vW=[!vW7!%S;BS78!vW9!vN%5Q6JQ6[!vWP_!vW&^!vW&9!vWW]!vWY]!vW<_!vW=_!vW7]!vWD:!vW9!vN%5Q6PQ6Z!vWPc!vW&!%L4$S7;!vWWa!vWYa!vW<c!vW=c!vW7!%KgBS7<!vW9!vN%5Q6RQ6Y!vWP!#`2%2!#`2%7=!vWW!#_vX2!#_v;2!#_v<2!#_v62!#_vC7>!vW9!vN%5Q6TQ6X!vWP!#_v%2!#_v%7?!vWW!#_vX2!#_v;2!#_v<2!#_v62!#_vC7@!vW9!vN%5Q6VQ6W!vWP!#_v%2!#_v%7A!vWW!#_vX2!#_v;2!#_v<2!#_v62!#_vC7B!vW9VQ6Wg034;S7Cg034\S7Dg035jS7EQ1}!t?$g0376S7Fp+030g038@S7GQ2Pg038]S7HQ2Pp,1SQ!s0&2sp!s1%!#pN+!s5&D!s51G!s50!#rv'!sD&!#re'!sE&!$UJ'!s6&E!s61!u~%nO1Q5OQ2PO1O3!s$5g039=S7I!s0$:JS7JQ4B!s^'4E!s0+C!s0'!$Wy&2n!wq$4g03;US7KO4S7LO3S7Mg03<_S7Ng03=mS7Og03?;S7Pg03@IS7Q!$Oi0!s%_]O1S7RO1S7SO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7!sb$^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jg03AWS7kQ!$&z$S7l!$Ig$7mQ1W!tn$SO1Q7kQ2:O1O4S7nQ7HQ!yc$BeS7og03D3S7pg03DS!sN'!sV/q!sV+EES7rg03FSS7sQ7jQ1^!%gl$7tQ7sQ!vr%!te%uO1S7vQ2:!sG&wO2S7x!sp%Q7N!sc&4VQ!wO>!sk%yO1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O4S83!t0'oQ!uH$G_S84Q82Q7kQ1fO1S85O4S86!tW-vQ4XQ4]Q7jO4S87!s@1_!s@$PQ7j!sh$z!w$$88O4S89Q5OQ7DO1O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?g03H!$Sc%!&4P%3sQ1_p+025!$;I~!$;ID!$Ac%!$;LU!$GE7Q5hQ5eO7S8@!$:h+h!$9lB!s+$;S8A!$CA/2:f0O2S8Bf!w6$CQ!$C:78Df0Q!$7j$28O2S8Ep,1Sp+038O!$@9$!$9v~!$9vF!$@q~!$@qD!xH2g03ImS8F!x$&!xR'!$?S?gg03JKS8G!$?U&sO2S8H!$?<%!xI;!$Sq&sO2f!$G>$!wO~!wO[q!$lr&2Q3EO1S8IO1S8JO2!$Tj+!s4$!$Xv%eQ1J!s7$S8KO!$Tu&8L!s/%!$Tr/8J!$Tr2!$To/!se,!$To$!y%~!y%4fCQ5IO1Q8Lp-0!~^te!s@<!$FOG8HO3S8MQ5`Q!$G='Q!$RA94O6S8NO7O7!$G\H!s}&!$GC'0Q8IO1O3!t5&!#4THi2M4__p!#C,$M!v`,25f1!#4g%!$Gd$!|3$OQ3wO2f2O2!$oE$!$Gj$sO2!xp3!#4}%!s+$Mf0Q4<Q2;!#4x%2<O!$My$<!{5-!|U~!|UAi2N!$O;&!vC%Ni2O!s8'!vO%O!$O=~!$O=d!z^Wb!yQ$!$N501^O2S8PO3S8Q!$My&8R!zBBQQ8GQ8M!z2'7!$NNE5Q26f0!ym%!tB%SO2S8TQ2>Q8SQ8OO2!yb$!$NB%1SO!$Tj$!#6n~!#6nEO:Q2{Q5Q!&I/$8UQ8U!#MG&?Q8UO1S8Vg03K2S8W!#AR$30Q!&fE%3L8S8XQ!#LD$1Q7GQ2PQ!#L:~!#L:SoO!#L:?Q7IO3Q!#L0'o!#L0'o!#L0'o!#L0-o!#L0$Q7KO4S8YQ7mO2!$QK$1!#I5&O4g03MBS8ZQ8U!#AQ$[!&fx$2Pg03MdS8\f0O1Q8XQ8Y!#I3'2O3O2i2P2bs!yj$PO2eQ!#PM+Q7LQ7nO4eS8]Q7CQ7DQ7MQ7qQ8>Q5!$P:$:!$PE'8X!sU$!t$'S8^Q8^O3!sv4q!sv$_!sv-xQ8=g03NaS8`!x&+2P!%7|%!%HT%3fO2S8af0O!%8v'_O2O2i2Q1z!u3$Q!#3`~CQ5E!#7t&P!#Ao5O?S8b!sA$RQ2Pf2O2S8cf1Q!#B+%O4S8d!#;}Xg03O]S8e!#4GT!#:r%!$gI$!&uP%2S8f!#<%'!#<dD8fQ5vO3S8!$ft0O7Q8NO7S8h!#<L'!toW!$]$$!t_J!tQ%!#6L'!#=&Di2R4__x!#<|$!&J-$;!x1,!%??'8O!&6f$6Q5{!&:m$!x+%i!sF&5{f!#=7+2!zF$!#=A$!#6m$j!#6_%!#=C0R!#=I$f0Q4A!#\p&Sp+01nO4S8k!tu$!#7%$!#FS~!$}@&2:O2S8lg03PAS8m!s;$O1O6!|p+!}s'jO2S8n!|z&o!s?-vO2S8!so%!v&'Q8p!v''Q8n!v+&qO2!#3I5xO4e!~N,83Q8<g03PbS8r!sN+1_Q!%,s&2n!%9<&2n!%>1%Q!~x$!sE-2P!#3}%!#6p'f0O!&?i$QS8s!#?K~!#?Kd!#?4@g03R6S8t!|},!{NAS8u!v,+f0!u}%1!s>$vf0!v>%3DO1!#>7~!#>7LS8wQ2o!x7-!#MN$2@Q1rg03R]S8x!%0>$8yO2S8zO2S8{O2S8|g03S=S8}!sc-8{g03S`S8~!#Un'!sD,O2S90!$ah'!sV&O2S9!s@$2Q25Q!sF3!t[-Q3NO2S93O2S94O2S95O2S96g03TKS97Q90Q91!s+$5g03U4S98!s4$0Q5Fp-0Q90O2O3g03UZS99!#3{&>!wj$!w~$!tI$!s=$g03V?S9:Q2>!&Gx%1i2S1y!sM$S!sS%S9;!|'7!#<u%!uj-Q8{Q94g03V]S9<!tF'!s%-1e!tR0!s18!sJ$!zL$!#?#%WCS9=!t|+WfS9>Q1e!t|&4O2i2T1m!sc$Ti2U1n!s1$US9?Q1JQ1J!tu&1JO2S9@Q8zQ93Q!tl82@!tlE!sJ$!tl+Q!tg'Q9>Q2@!tb,!t]%!tX'AQ1rQ1r!tX'rO2S9BQ8yQ3Ng03XJS9Cg03XoS9D!t\,8xQ8x!tT:9D!sr&8xf0O!#kc&0S9EQ4VQ3N!wa'NO2O<OBOBO<O6S9F!#4Ik!#WG$!z`%G!#W:+93!#W:'94!#W/'9H!s/'I!#W2/93!%+~39J!#W5/!sk,!%+~%9K!#5lD9HQ5LQ57Q5MQ52Q5NQ4|fB!%'B$9L!#b:$!#R~,!s%77HQ5Pg03YNS9Mg03Z:S9N!z>%ZcS9O!sJ$RO2S9PQ!s?$Q!s:%4\O2S9Q!s:1[O2S9RQ!sg'[LS9S!s1%\5S9TQ!z[+U!sX'ZO2S9VO3!s6'SO2S9W!#I7$S9X!~9$\^S9YO2!#8:&O3!#8<'!#D:$!s+0!#D7$f8!s64!#D`$8O2S9ZO4S9[O4f2!#Dg+f!st1!sT%6O2S9\f4!sM-3!t=:!sW%7O2S9]O4S9^f5!s\,O4O4S9_!$zufaQ2PQ3~O2S9`Q5b!${$%3]JS9!sA$5s!#Ea&!vi$bO3S9c!#Ry&9d!#ZE+!tQ:h!sHD!#TjVg!#GI,1Q1aO1S9eO2S9!#EkH9fQ5`Q9`!#Ek'S9g!tv[!#]_8:O6S9h!tTB!#W$$!%0s$_O2S9i!t_-j!vW~!vW%kO2!x7+k!u?;;O6S9lO7S9m!t_~!t_%4O2S9n!tb+o!tb;<O6S9pO7S9q!tbD!tK@s!y]1!#N$$9r!tP+s!t,f!#M>'S9t!su,!#py<!#]JA8G!#cu/1:!#cu-7S9uO8!s$1!#d0ERi2V4__x!#HW$Vi2W4__x4!s4$Wi2X4__x5!s4$Xi2Y4__x6!s4$Yi2Z4__x7!s4$Zi2[4__x8!s4$[!s+$;!s+$Mi2\4__p!t-%\!#9;D!#Nt$7!#V4$@Q1Jf!y1$vO2S9wQ5o!#sU+8O2S9xQ26f8f!%rA$9yQ25f;Q26f7!|e$!%+2'2:f9O2S9zf=!s:%9xf?!#M-%J!sp%{Q9{!s@%Q2>f8!%Yn%!#<6'!s+M!#P`0V!s+$W!s+$X!s+$Y!s+$Z!s+$[!#gO-!s+$\f0Q8EQ26Q41!#uZ$9|Q2Z!%`<$3GO1!%am$!s0$!%LC+!#]{&p,1S!$x>,!#^h&!#Jq$G!#NY$jp+01kp+01lp+035p+0!sF%;!%|H+D2O!#Jk$<!#J/,!#KI~!#KI?!s+$N!s+$OO4O3O6O8Q2{Q!#bd-8VQ!#bW2!#^y&jO2S9}Q1^!#_f$VO4Q!#_R+Q!#_M/82!#_H$!zl$PO2S9~!#Rz283O4S:0!#R}-6Q8;f}Q26!#T'%85O2S:1!s4'2O2S:!#Sl586!#Sl07Q8:Q!#Sg,4YQ!%Vr$!#W1&G!#S[$!xS%!#PN%p,1S!#SO+!#SL~!#SLE8uQ8v!#i+~!#i+RQ!'8Q&!#P5,8x!$1V$:3O2S:4O2S:5O2Q8}!sP$:5Q!#QR%;Q2>!s9&O2S:6!#3S%!s=+!sz/1rO2S:7O2S:8O2S:9O2Q97Q2;Q:6!s+$9Q98!sb$;!#P|%2;O2O3Q!#Pw<9;!xi'!#K^$!vs$2Q:5Q:8Q!#P6^!#OI'9@Q:4Q:7!#O>_!#Ne'9BQ:3!s/$CQ!#NPKEQ4]!sc%O<S::OBOBS:;O<O6!{0~!#NE$!wt%<!#NE+:!%Z++:!%Z++:=!s/'>!#NE/:7!#NE3:?!#NE/:!%Yt2:@!|S%f2!#Mm$:AQ:=!|Z$<!#N:4Q9L!%Ej\!#?IX!#|@41UO1O3S:B!#@V&:CO7S:D!#@[ix!#g@K!yb$5Q8BQ26Q8O!#;_$:EO2S:FQ25Q5oQ2>f1!%n8%!#<y-!#4<$p+03;O2S:!#3B$!#:tF!#48$!#:t~!#:t`vO2S:HQ4X!#:t$]!#:t79}!#:l-!#9w37!#9w0!$:^'!#9|/!%fT%Q1{p+01F!#fW%1{Q!#fP'1{!#9x~!#9xO2!#fF]!#~N1zO2O3S:IQ8tQ:I!#fWG!v1-]f0!si$S:JQ:J!#f`&!#;b~!#;bUQ1{Q!#;C%!s1%Q!#en-1{O2S:KQ2>!sN'S:!&9`%!s<,!}?$M!#;5$:KQ:L!s+$MQ98!s/$K!#;5%:K!#;5C!yz%!#`}&{!#;2'!#8^~!yn$:<Q:>Q:?Q!#7G&Q!#7@{!#69E!#S9D!zK-!sS?:I!#6cU!#6M$!xn&]f1!{&&!&#u%:N!#6`5Q!#6S~!#6S~!#6S-:HQ4_!#6H>!#J>%8!#J>0!#6P39O4eg03]mS:O!#6U$O2S:PO6!s$/g03^NS:Q!#vq/!$K&$nQ8?O3O4S:ReQ:Rg03_[S:S!sB$E!u&+8YO3S:T!s[&89!s/'!$Kq&!$L<'!$Ll+!$N#'q!t9,!$Kt'O3S:U!$-m+S:Vf0O4Q!tp'!t@$Q:VO4S:WeQ:Wg03`oS:X!$X>%1Gp+032Q3?O2S:Y!'Mf-Q!$Xc'!sK+AO2S:Z!'M[$:[!sG5!'KB%\!'K:$:\O2S:]Q1`O3S:^!sU<c!sU&_O2S:`!'MW$:a!sU<m!sU&bO2S:cQ1qO3S:d!sU<r!sU&eO2S:fQ1tO3S:g!uS6CO2S:h!'O_$:iQ4vO2S:jO2S:kO2S:lO2S:mO2S:nO2p+02lQ:XQ:[Q:np+02k!s4$^Q:mp+02j!s4$aQ:lp+02i!s4$dQ:kp+02h!s4$gQ:jp+02g!s4$iQ4vp+02fQ1K!#gO$!s$'!tw,!wd$Q!$6K'2!$6K~!$6KY30O!$6KM!sT$4E!s0+C!s0'!$6K&!'W5%!$6K%:oQ7vO2!zY1:Z!v3&:oQ7kQ1WO1S:p!sL4]!sL-l!sD4`!sD-PQ7mQ:pO2S:q!sO4c!sO1OQ7QQ7|O1S:r!%]w$!s_%s!s_4f!s_0:r!tz$rO1O2S:t!sT4h!sT,88!sD&4vO!$bI0:ueQ:ueg03aJQ:o!y%&Hg03bXS:v!#q#$c8S:wO2S:xg03dFS:yQ2PQ:wQ1JQ7vO4Q7HQ:xQ!s=,QQ:p!s=6\Q7l!s=6cQ:q!s=6mQ:s!s=6rQ:t!s=6vQ88O4Q5OQ:x!yM3S:zO3S:{eS:|Q:{Q:XQ!#Tw/!#Jk$}O2S:!#A4$5Q5q!sC$2sp!sD%;0O2S;!$II$5Q3yQ2>!%Y&,!sH$2O2S;3!sH&2E!sH$D!sH04O2S;5!sH'H!sH$G!sH06O2S;7!sH'!#BB$n!sH0!s'$9!sH'N!sj$!%Y;+!sD$:O2S;;!sI'!#=`$!}-'O2S;<!s}$!&<E+IQ11Q!$wj$S;=O2S;>O2S;?!sh1E!sh-@!sh$E!sh2!&2$$;AO2S;BO2S;C!sh0!~:%1!sh%DQ!$'L&31O1Q!s[%EO2S;F!#62$;GO2S;HO2S;IO2S;JO2S;KO2S;LO2S;MO2S;NO2S;O!x=$;Q:}!#^:~!#^:FAQ8Df0Q!$\a+;!$\a~!$\a`!v0/!vB%!v6uf@!#X5$;P!$b8veQ:CO7S;Q!%uzIbQ8GQ!#Wo+;R!$U7H!$T~-:!z_$S!#Vh$!|z%T!#ld3;f0!$TZ+!xq2I!w{-!xq~!xq5O4S;UQ:XQ;1Q;NQ:XQ5qQ;0!$<W$!y5~!y5?Q!y-$!y'Z!%{`+!x7E!t1$zQ!wr1Q!%z,/!w_~!w_EV!w_$3Q;MQ:XQ3yQ;2!$lt~!$lt~!$lt9!#R1A8G!$A/-e!$`O-h!}\R!#f>$!&1[&!$m:7f0Q2C!#=S'p+03:!#7N~!#7NLS;W!}B~!}BF!#}3'!#}<E!$7T%Q9M!$6u&!$7:1]O2S;X!s:'!$7C'!$78%Q9VQ!$6Z&O3S;YO3Q!$6W0S;Z!$6Z=9\f9!$5N19!$5N%9O2S;[O4!$6R$!$5w59Q9]O4!$5j0!$6q'!sj%4O2S;\!$6_99Q9ZO4f9!$6R1;]!$6R`!#bS$fO2S;^!$3i/S;_!$,b`]!vP$fQ9`O3!t$$!$7D1YO2O3S;!t>,a!$1e~!tA$bO2S;b!#]]G;b!u&$f!$-g+;c!tnZ9l!s@<p!$7KQ=O6S;d!v#Y!#h6&;!wV&!&7X+;e!t>;>O6S;fO7!s$%!wf~!wf%8!$8-+;g!tb;?O6S;h!t\\!$7K<@O6S;i!t#E!$6cD!$66,;RO8S;jO8S;k!$57&S;l!$5>J!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[i2]4__x!s^%]!#:9%B012M!s+$\i2^4__p!$5t$^i2_4__p!$5t$_i2`4__p!$5t$`!#71P26Q1ff8!$]J'8f9!$5T'5O2O2Q!$50$<Q25f=Q25f>!#NV%1]f3!sO&7!sO$3wO2f?!#Uv&Q25Q9zfA!$5J'CO2Q!$5@%>f8!&Uw0000S;m!$5/:S;n!$5>c]!#=X$!s+$!$5D%!s+$^!s+$_!s+$`!$5V$9|Q4;Q3yQ3xQ2;!$4o+!$5^`!#>t,!&ac$j!$5]&2<p!$5]8!#j:-!#E=~!#E=AQ:XQ;5Q;LQ:XQ2EQ;4!#wO~!#wOd!$Bq\!#9L'!#DsLS;o!|U'Jf0!#Df3S;pf0!x|+!xL%O!&MY$!#Da~!#DaGq!#Da~!#DaV!#4\A!#Dd1!#DPA!#E#-VO2S;r!#Dd,!#Da5s!#Da=!#C`$5O2S;tf3Q!$S{&!$SH79\O4!$Sq-!$TB-!sK+!#E`%^f8!#D82u!{-C!#CXD!#BbD!#A<\h!#AVn!#A;<;f!s@<eQ;h!#@Z&!#@^];gQ!#>eF!#ADc7!#AD'!#@@:AO6S;v!tY-;j!#?F$w!s,%x!#?Mn!#??4!#?7$!#?/$!#?#$i2a4__p!$Mu$ai2b4__p!$Mu$b!}kT!#?F$7!#?F'7f8O2S;yQ9vO2S;z!#fc'f7O2S;{Q26!sJ%O2S;|!$Mj%!#?e2f?!#?j46!#?j+@!#nf-!#?d%B!s0%;{fD!$N:'!t@$}Q2>f7!#?u3!#?l6~!#?lc!#?fA!s+$a!s+$b!#?r+:Q2EQ3z!#?xb!#?o'D!#?oI!#?i~!#?iV7Q;KQ:XQ2HQ;6!#?i~!#?iE;oQ!#=p$G!#=p'HD!#=p~!#=pM!#=m~!#=m\!#31;!#[S2!#=R'S!s+$UQ;rO3!#=R%Q!$j`K;tf3!$if,!$jA7!#<}%5Q;\O4O4!#c%Z!#7}87O6S<0!s[R8O6S<1!s[R9O6S<2!#=I~!#=IF!#W^H9c!#W^1Q!#W@+!#WH~!#^a%!&T;'<!#]d$!#Ig'!#W2/!#<h$!#<a]!#<OA!#<G$!#<?$i2c4__p!s|%ci2d5__p1!$@'$di2e!s5$!&sY$e!|iT25f5Q25f6Q25f7Q25f8Q25f9Q25f:!#<J&!#<6%0!#<6%3O2S<4!#<9&<!#<9-O!&hg03O1f4O2f>!$cq-6!#<n$!s7,5O2S<5!#<n$6!#VT%S<6Q2>f5!#<dE!#<UE!#<CM!s+$c!s+$d!s+$e!#<U'2dQ49Q2HQ3{!#<^2!#<@+E!#U:?!#<1'4!#U#2O!#7}$!#s8~!#s8H<7Q:XQ;9Q;JQ:XQ2KQ;8!$%3~!$%3M9|!'?[++037!$%8~!$%8~!$%8hQ!$%1z!$Q>N40O2!#7V$!$%4'!#5}-!$%>U!#3r&40O!+~[&Q!$%@:K!x~>!|R~!|RE8!|R$;Q;I!|R$NQ;:p+02T!#BW~!#BWe!#8u<!#Bi3;Y!#BHF9[!#XT'9\!#Wq0!%,^1;t!#Xa-S<9!#uv'9]!#XR2!{AZ!#WA~!#WAI!tP<;i!s@<v!#CsQBO6!sXRC!sX>!~jI!#Wp$xO2S<:!#CE2!tC:DO6!#C]2!#CcI!taF!t^%OO2S<;!s4'ZO2S<<!tl%<:!#fF3!#Z|r<<!uwBEO6!ucc!t7%;!uBa!%01<F!tpH!s|:!#v~;G!s|0!#v,+!#][~!#][6!s+$!#H2%!s+$c!s+$d!s+$ei2f5__p1!$YC$fi2g!s5$!$gn$gi2h!s5$!#vk$h!#6We!#HH8!#]l6f@Q25fA!#Hf,f5!#H[&B!#H[2!#Ha&6Q;yf6!#vr'EO2Q9z!#^7%H!#^A'JO2Q!#vc<!#]r~!#]r2!s+$!#HU/!s+$f!s+$g!s+$h!#Hg+mQ48Q42Q2KQ3|!#Hp82jQ2gQ2S!']M,!#w'8!$Kv&!#Hy'1p+032p+033!#w+9!$``$!#?]~!#?]I=Q:XQ;?Q;H!s/$<Q;>!$=C~!$=C~!$=CV!%?W$YO2!#wQ0!$=Kb6Q2Y!$=KC!'w+,p+035!&'W~!&'W~!&'Wn!#Kb~!#Kb7!$73$i!#KO4!s]C!&+^';=!#qD'!#L%Vf0!%=0'>f1!st$!yE9Z!yE~!yE]O4S<>Q:XQ;CQ;G!s/$@Q;B!#3J~!#3J~!#3JU!#a+$!#3Bn!#^F&!#3GBd!'sI/34!#3G~!#3G~!#3G~!#3G~!#3G+!#9>%c!~h,!#3OVA!$@3+<?!#3RZc!#3R,AO2S<@!yS9a!yS~!yS]O4S<AQ:XQ;FQ4v!s/$DQ;Ep+01U!yo~!yoI!#X7J!$2i+X!#sd<!%]ID!%\@D!%ZHD!%Y1D!%WrD!%VXD!$F6O<?O8!#O#~!#O#,!wyD9wQ!$+>$:Q26f6!%S&,9xf<!$'d'>O2Q;}Q!$']&;A!%RfQ!#Lfa!#K|+!%RUs!%RP?!~F%!~p~!~pI!$~<3O!$~B'!#ro&g03dfS<B!$~D%3!$~D~!$~DZ1O!$~DN1!$~D'1!$~D'1!$~D-1!$~D-<CQ7iO2S<DO2Q2>Q<D!#i~&!$t`-<BQ<CQ7uO2S<E!sO&E!sO>yO2S<F!sO&F!sO>zO2S<G!sO&G!sO>{O2S<H!sO&H!sO>|O2S<I!sO&I!sO>}O2S<!&KJ%<J!sO>~O2S<K!sO&K!#I+$!sO780O2S<!'z0%<L!#=+$!sO81O2S<M!sO&M!sO'!%#y2!s$%S<NeQ<Neg03f0!t^$HQ:v!%O~$O2S<OQ:y!%P4%7iQ28!$~P$!s=0u!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~Q;=O4S<P!s@380Q;AO4S<Q!s@41!s@&RQ5OQ<OO1S<S!{m7S<TO2S<UeQ<UQ:X!|}$!w>'!|'+3!|'+3!|'+3!|'/!-$Z$<VQ4Sf0O6S<W!wm&WQ1IQ2WO1S<XO!&DF&0S<Y!t4$!t:O<V!&?`&!t0%Z!t0&Z!#Ba%!t$'[!t$XT!s{%\!s{&\!s{2]!s{XU!s{%^!s{&^Q!uz1_!%$8$<`O2S<aO2!%/S$g?S<b!t',f!'3S&!#X:-:g03h]S<c!sN1S<d!t9&d!t90eQ<YeQ:XQ<[Q<a!t5%j5S<e!u0,!t5<kSS<f!sN1S<g!t5&g!vE0eQ<[!t5%]Q<`Q2PQ<e!v0,!t09Q<f!sI1S<h!t'&h!t'3]!t'%_Q4v!t'$bQ<V!s|;c!sB&S<i!su&i!v13_e!#;/,!xN2g03lkS<j!#:~%5!#:~~!#:~Z3!#:~O!zf=!#:r'k!}t%3S<l!vR&l!vR0!{j3<jQ<k!}K-3S<m!s_&m!x&0!s_:T!sZ%n!sZ&n!sZGU!sZ%o!sZ&o!to1!#8Z+S<peQ<peg03n6!x4&4!x4~!x4\2!x4P2!x4+2!x4+2!#7/-2!#@4,Q!#8b14SQ<X!s=6!&qE%2c!sB6T!s=9U!sp%!#9I,2S<qeS<rQ<qQ:Xg03oES<s!%I5%4Q<kQ:yg040SS<tQ35Q7sQ!&rl$!%7c$!-=W%<uO3S<vQ7pO4S<wO4S<xQ25Q!sp3Q!sk&w!sP&yO4S<z!sP?t!sP&{O4S<|!sP?sQ7vQ1IQ3ZO1S<!-8S&67O1S<~O1S=0O3S=1Q5jO4S=2O4S=3!svD4L!sy$VO1S=4O3S=5!sf&6O4S=7!t^G!'tX+lO1S=8!xX$1S=9!&gX&[!s6%:O3S=;!t,&<O4S==!ueHWO1S=>Q=9O3S=?!sf&@O4S=A!sfEr!tS$9O1S=BO3S=C!sf&DO4S=E!tNG2!v:$F!u`,!+p?&S=GO3S=H!sx&IO4S=J!sxD=GQ=>O3S=K!s^&LO4S=M!s^D!+Hf$3S=N!s^&OO4S=P!wgJ8I!u$%QQ=FO3S=R!sk&SO4S=T!skG!y~$=UQ2kO3S=V!sf&WO4S=X!ukEBQ=UO3S=Y!s^&ZO4S=[!#?N$=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2Q:X!#7,%1iO!&NK&1hQ<uO2!+-I$=h!#[t6!#[b,!#\$4!#[thtQ;PQ4|!#Vv8!#bt2!$4<%c!$4G'!$42$!$4#+!#c;C!$+1[!%%{%nQ8PO3S=i!$+?J!t$F!%p>-!-J6&O3S=jO!$o/5O8!$,Z\<0!$,B^<1!sdE!#]oO!w<L!%jq+WO2S=!|h$l!#sI'!#^Ve!#^D&!#^;8!|G%]f3!&+0$2!+KO'f2O2S=!$'S/!~A$5!$+5&<5f8O2Q<6Q<6!sn,5!+8,%!#^Ec!&r>+!#^,$!$&VA1hf6p+039p+03=!#]P/!#]J$!$&=~!$&=Eg041_S=n!+Oh'=o!,wi%2PQ1gQ2:O3S=pO1S=q!s<'_Q1]Q2@Q1gQ1hO2Q!&[]$!sd%rO2O!++B&=sg042@S=t!sF,uQ4{!#Ew+=r!#Ej$=r!sE$!we'S=vg042gS=w!s`,xQ2>!t`&2S=!,0Q$!s7$!sk%6Q=r!&^7%!sk'zg043NS={!sk,|Q=p!u='h!uS$!sS'}g0444S=~!sS+>0!sS,=rQ1_!sS+>1!sd$!s=$2PQ=!,Nh,1JO2S>2!vb-J!vb%>3O1S>!+ud'!sV+]!-JR&d!sk35O2Q2s!vn->6Q=t!sL37Q4sQ25Q4dQ2>Q2s!+S~%!sY'8Q=w!sY39!vW$!tf$2S>:!vh'J!t<$!w`$s!vh1>;Q={!sl3<Q>!%k4&>5!vi/>=Q=~!sT3>!sT,2s!sC+!sZ,?!sk$!sC%!vp%G!sf0@Q!vZ,G!vZ7!sU1AO2Q2!zJ/>B!vZ$!sL1C!vZ&5A!vZ$r!vZ2D!vZ$!sY1EQ!vO0!z9&2!z92>F!vO$!sa1G!vO-A!vO0H!vO$!sT1I!vO-!,Ld+!sZ,J!sk$!sC%!vO$!#k#+rO2S>K!zA-!-Dq$S>LO1S>M!s<'n!ve1rQ1d!sk3NO2Q2q!ve/OQ=t!sL3!%xg$!+er%>Q!zL$h!s:$q!s:$!v5,RQ=w!sd3S!vj$!v_%S>T!v{'r!tG$!v{$q!v{2UQ={!sl3VQ>L!v{'N!v{0WQ=~!sT3X!sT,2q!sC+!sZ,Y!sk$!sC$!v{$p,!+g1&>ZQ!v`'!s;%!v[,!sK-[O2Q2p!vV/\Q=t!sG-]Q!vF&o!vF$p!vF2^Q=w!sT-_Q!v60!,/a%2p!v62`Q={!s\-a!v1-[!v10bQ=~!sO-c!v+-pp,1!+=++>d!sa$P!t:$Pf5Q5FQ5GQ!+`o%!u%$Q>QeS>eO1S>fQ!&1d%>f0!sD&S>gf=Q!sE%hQ!&H7,!sE'ifE!%\_$>j!#8e'!$d5$>f@!}F&S>kfM!sL&l!sL,!#ki$fH!sL+mfU!to1g!to$4{eS>nO1S>!&Jf,P!sc%P!sK&S>!$V^0!#HBQ!#wk;!&^\%44ZS>q!$q^2;r!&^$&45FS>r!s1&o!s-%6P!$k9&>s!%0]&UO2S>tO3S>u!s9'!'#?%2S>v!#XL%!$ro+!$rf$TQ2!&dx%>wQ9WO3S>x!sH&!tB$Q>sQ9RO3!s:'t!sC4!t8%TO2S>yO3!s~&>wQ>vO3S>zO3S>{!tK'Y!w:$!$soAFQ2!$sF$!s<?;t!%OU1!sU1;\!sE/!#KY0!$Y=-c!sl1!#KtXg046nS>|!#K6U!#Gk$!wE$}Q8tQ5g!#Gl&6S>~!#HgH9n!s`$!#L}$a!wD$}!$Tn%4WO2S?0O3!&`i&}O2S?!':q/!#KDX!#JHF!t@$=8O2S?!%0{'!#L_G!s=9!v~W=j!vs3?3!vsI=i!vs3=jQ5bO3S?4Q?2!v`e<1!$\,]9nQ8H!$[z2<2!$[Pc?1!vN0!#P#I!#Oy0<u!$iT&!&3o+!#OynB!$/??>Lg047RS?5!#:D%?6!#:\$f2!#<}'f5O2f3!#<o+!#8G+4O2f6O2Q=pQ!sg,7!#AJ&]f4Q1^O!so+gf3!sV%!so-f!%wp$6!sT%3s!$Vc&!'&S$!tX%6Q2:!'a8%]f5!#[:+!sk%!s+>!#Q5I!s+$\!'DS&Q2>f\Q1gO2fAf\f@p,1Sf]fFf;fbp+02[p+03OO!#Ok$<i2i7__sat2!+kX$ii2j!s7&!ww%ji2k!s7&!x&%ki2l!s7&!+mA$li2m!s7%3!'O>$mi2n!s7&!&@u$ni2o!s7&!%1Q$oi2p!s7&!$<s$pi2q!s7&!'FY$qi2r!s7&!+mS$ri2s2H!se%si2t2H!tn%ti2u3H1!s?%ui2v3H1!s@%vi2w3H2!s@%wi2x2r!t;%xi2y2q!s2%yi2z3H2!t2%zi2{3H2!tP%{i2|3H2!sM%|!sk'}3H2!uK%}i2~2r!t+%~i302q!s2$30i313H2!v%$31i323H1!vG$32i333H1!ve$!un&vi343H1!wB$34i352r!t+$35i362q!s2%6i373H1!tr$37i383H1!tr$38i393H1!sr$3!wT%ui3:3H1!s`%:i3;2r!tY%;i3<2q!s2%<i3=3H1!s3%=i3>2H!tq%>i3?2H!tp%!#V=$ti3@2H!to%@i3A1r!s1$Ai3B1q!s1$Bi3C2H!tl%Ci3D2H!tk%Di3E2H!tj%!#WC$si3F1H!s7$FQ=he!#y+%!#Z5%Q8XQ<kQ7mO2S?8!+kH'6Q1]Q?8!|E,O2eg047oS?9Q<kQ<vO2eQ35p-0g049:S?:!#fQ%<wO3g049WS?;!#fr,g04:aS?<!sL-S?=O4Q!sv%?=O2!+g5,101eQ<xeS?>Q:XQ<zQ=gQ!'@B0!#Fg$5~O!#|7$QQ!%wD$5~!$~Q~!$~QE5mQ!+z`13>O3S?!xG%!%RW~!%RWF?@p!,KJ%8lQ!':?-!y%6vO2S?A!#O|$?BO2S?C!y/'A!':/$!y/&!x2&7w!y&+Q!x},yO3Q!xx0Q!xs,yO3S?D!xs,D!xs6z!$%u$|Q=f!xQ$DQ26Q8a!tJ$!$Oj~!$Oj}!'em-!#CiD!'Bg+!$NiN8!,2e&8j!#;:,!$NY-!&0?+=O!$U$~!$U$~!$U$~!$U$J!&/q-y!wjP;SQ!+}S0!wb+!&/0+!wb~!wbO!#9'8jO2S?E!#m6&!~z&E!~z8t!~z7{!~z>{O3S?F!~z,F!~z6|eS?GQ:XQ=3Q=eQ!&?G%!ts&!#8x$<}O2S?HO2S?I!tp%!s>%=0O2S?J!tu&!s^&<}!s>&KQ!,5N%4;>S?L!tp+1NQ?HO1S?M!&Qf$5jO3S?N!#48~!#48~Q!,9M-!sH:!,/3,!#Q\\!#L'1!wZ$OO3S?P!$\x&?Q!#LnO!wm%RO3S?S!#Lt07!#LpI!};'!,9G$!'g9$!,0:'?T!y`/f2!u%&UO!'QU+=0!{K+!#J_9;!#>D1!,0b&4S?V!t]$!#6n~!#6nF:XQ?KQ?N!#Ah~!#AhF!$$}2!#[q$!zz,!#SS?OQ5`Q?R!#SS&!xg:Q?Kf!'uV~!'uVKg04<>S?!&^F&4Q?HQ4]!#3E~!#3E~!#3E+?Q!}+V!&cs&!|l%X!#@76Q!#G_~!#G_NY!|4~!|4G2!&C7a!#6\E?PQ>}O3S?Z!#\G1!xGA!sg$!,?C%Q?XQ1r!#Ya2!&D#3!#5J~!#5J@8~g04=SS?[!$D0'4]!#7}%!/CI&rO2S?\Q99!$C~%?[Q8xQ26g04=m!s]+!sU'!&pG%!,'7'!'&8+!#6V~!#6V~Q!$ye'>}!#6VC\!#6V~!#6VLS?]O4S?^Q!-|u&Q?HQ!-}p,1]Q?HQ:3O2S?_O2!&g+$Hf1g04>OS?`!s[-`Q1<f1O2S?aO2S?bQ2>Q?aQ?_O2S?c!#D[$!s<+!s~%!#vJ$O2S?dQ97Q?bQ?c!sJ3!'2+-rO1S?eO2S?fO2Q9:Q?bO1!&wL@?aQ?a!z'&!tg%gQ?_Q?f!'3[9]!'2eD!sJ$!}t$!s|$!'Z}-1]!'Z}9?hQ?HQ?H!tX'HO2Q:3Q?eQ::!'Yp$f0O4Q?d!#6,~!#6,H!#605!'ryZ!#?jAPQ!'plMfQ8GQ?Z!#F-'!#H-`b!tI0S?i!tLG5w!tL+S?j!#mGH!yq'!#k>&0!#=L%k!'r3$>f1!{N$k!#6=%l!#Mm+f1!'r6$>f2Q5{!|5%m!#k54f0!}1&H!-;4%fFO3S?n!tY$!#3d~!#3dEi3G3Hx!#f8$G!{x&!/0U%O8!$s+2!#^`%!v=%oO2S?p!#;c&A!#JU-Q25Q!#Px&Q!#Ps1oO1g04?6S?qQ4DQ=!w4%O1!#Q&%!#Sa%!#SA/=1O4!#Si3=2!#Si<=2O3S?r!#Si+r!#Si4=3eS?sQ:XQ=7Q=d!#Si74LO2S?t!#M2&!#Sf%4O2S?u!#Sf04L!s>&v!ul9tO1S?w!#Sa-x!#Sa~!#Sa~!#Sa~!#Sa=!wR%yO3S?z!~r+{!#SaP!wh$|O3S?}!#Sac!#SO34L!#[r+f2!t;$!#SLAQ!#S4~!#S4QvQ?x!#S4~!#S4~Q2PQ?yQ5`Q?|!#C\Cv!#C\~!#C\LQ!#S/-t!#S/~!#S/~!#S/0{!#S/]!~=%~!#S/~!#S/a!#S+~!#S+~!#S+Mz!#S+$@0!#S+]~!#S+~!#S+d!#M^/t!#M^2t!#M^$@1!#M^,Q!#MY+t!#Kf$@2!#Lm%@1O2S@3!#>D$!s<+!so%!#MO'@4Q97Q@2Q@3!sJ3?eO2S@5!#M?$@2!#M?H?gQ@1Q@5!#M4_?h!tN$t!#L[&t!#L[8@4!#L[~!#L[~!#L[Vz!#L[S@0!#L[4!#K=\4LO2S@6!#K=/@6!#K=$@!&_4$!#J}6Q!#Jh~!#JhLp!#JaN!ua%!&b?'Q?A!#Ag-Q25Q!#Gp9@8O1Q!#JY%4!#BR$!#JY?5!#JY66!#JY=6O3S@9!#JY'@9!#JY57eS@:Q:XQ==Q=c!#JY7=9O2S@;!#JY1:O2S@<!$pp$@=!#J\'=9!sA&>!uj9;O1S@?!#J\,@@!#J\~!#J\~!#J\~!#J\=!wU%AO3S@!'1$'@C!#J\P!wh$DO3S@E!#;f/S@F!#J_g!tr%G!#Jb-!tA$H!#Je~!#Jep@>Q@@!#Je~!#Je~Q2PQ@AQ5`Q@D!#JeB@>!#Je~!#JeX@;!#Je~!#Je~!#Je/@C!#Je]!|R%I!#Je~!#Je~!#Je~!#Je~!#Je/@B!#Je%J!#Je\@I!#Je~!#Jep@;!#Je1@;!#Je%K!#Je7@;!#Je%L!#Je&KO2S@M!#Je%L!#JA+@;!#Je,NQ97Q@LQ@M!sJ3!#Je$O!#Je%L!#JeLKQ@O!#Jeb@;Q@;!#Je%@;!#Je9N!#Je~!#Je~!#JeU@B!#JeTJ!#Jen!#5Z$P!#Je0!$fe%@Q!#Je~!#Je~!#Je7!ua%R!#Je/:!#3=%S@!/,F%!#G|:R!#Jh+:!sp$!#Jh@;!#Jh6<!#Jh=<O3S@T!#Jh+T!#Jh5=eS@UQ:XQ=AQ=b!#Jh8>O2S@V!uZ%@;!#n60!%B~$2S@W!uZ9VO1S@X!#JX-Y!#JX~!#JX~!#JX~!#JX>!wE$ZO3S@[!#Ig'\!~aG!#mup!tV%!$1G%@G!#J2~!#J2qWQ@Y!#J2~!#J2~!x<$ZQ5`Q@A!#J2CW!#J2~!#J2YV!#J2~!#J2~!#J20\!#J2^!|H$^!#J2~!#J2~!#J2~!#J2~!#J20[!#J2%_!#J2]^!#J2~!#J2qV!#J22V!#J2%`!#J28V!#J2%a!#J2&`O2S@b!#@P%a!#If,V!#J2,cQ97Q@aQ@b!sJ3!#J2$d!#J2%a!#J2L`Q@d!#J2cVQ@V!#J2&V!#J29c!#J2~!#J2~!#J2V[!#J2T_!#J2o>O2S@e!#J20e!#J2%f!#J2~!#J2~!#J28!ua$g!#A_%R!#GV,!#GK:g!#J#+9!se$!#J#@?!#J#6@!#J#=@O3S@h!#J#+h!#J#5AeQ:XQ=EQ=a!#I|7!wp%i!#mf1BO2S@j!#J101r!s>&k!ud9iO1S@l!#J1-m!#J1~!#J1~!#J1~!#J17!#:b$!+lD'@o!#mXP!w]$pO3S@q!#J?t!y8%r!#mU-!t>$s!#JI~!#JIqkQ@m!#JI~!#JI~Q!%@H%`Q@p!#JICk!#JI~!#JIYi!#JI~!#JI~!#JI0o!#JI]!|R%t!#JI~!#JI~!#JI~!#JI~!#JI0n!#6e%u!#JI]t!#JI~!#JIqi!#JI2i!#JI%v!#JI8i!#JI%w!#JI&vO2S@x!#@r%w!#I},i!#JI,yQ97Q@wQ@x!sJ3!#JI$z!#JI%w!#JILvQ@z!#JIciQ@i!#JI&i!#JI9y!#JI~!#JI~!#JIVn!#JITu!#JIn!#5Z${!#JI0{!s=&|!#JI~!#JI~!#JI7!uJ%}!#mU/BO2S@~!#JT-!#Gn9}!#JT+B!|v%!#JT?C!#JT6D!#JT=DO3SA0!#JT'A0!#JT5E!#JT$JQ=`!#mR8FO2SA1!#JT1GO2SA2!#m_1F!s>&3!ud8A1O1SA4!#JT,A5!#m_~!#m_~!#m_~!#m_>!wR$6O3SA7!#J_&A8!#J_P!wh$9O3SA:!#mxu!to$;!#J_-!t>$<!#J_~!#J_pA3QA5!#J_~!#J_~Q2PQA6Q5`QA9!#J_BA3!#J_~!#J_XA1!#J_~!#J_~!#J_/A8!#n&^!|R$=!#J_~!#J_~!#J_~!#J_~!#J_/A7!#J_$A>!#J_\A=!#J_~!#J_pA1!#J_1A1!#J_$A?!#J_7A1!#J_$A@!#I}%A?O2SA!+5j%!s<+!so%!#J_'ABQ97QA@QAA!sJ3?eO2SAC!#J_$A@!#J_KA?QAC!#J_bA1QA!%31&A1!#J_8AB!#J_~!#J_~!#J_UA7!#J_SA>!#n&oFO2SAD!#J_/AD!#H;$AE!#n&~!#n&~!#n&8!ua$F!#J_/GO2SAG!#H+,!#Gy:F!#J_+G!sp$!#J_@H!#J_6I!#J_=IO3SAH!#J_+H!#J_5J!#J_$MQ=_!#J_/A!$z%%@V!#JE1G!#pn$AI!uJ92O1SAJ!#JE-K!#JE~!#JE~!#JE~!#JE-A!'VV&SAL!#y<F!#IkkA<!xR&]!#IW~!#IWqIQAK!#IW~!#IW~Q2PQA9Q5`Q@Z!#IWCI!#IW~!#IWY2!#IW~!#IW~!#IW0L!#IW^GO2SAM!#IW~!#IW~!#IW~!#IW~!#IW0:!#IW%N!#IW]M!#IW~!#IWq2!#IW22!#IW%O!#IW82!#IW%P!#IW&OO2SAQ!#?u%P!#I3,2!#IW,RQ97QAPQAQ!sJ3!#IW$S!#IW%P!#IWLOQAS!#IWc2QA2!#IW&2!#IW9R!#IW~!#IW~!#IWV:!#IWTN!#IWoGO2SAT!#IW0T!#IW%U!#IW~!#IW~!#IW1A!$vG%@g!#IA-!#Fu9G!#IA+>!v=$!#IA@K!#IA6L!#IA=LO3SAV!#IA+V!#IA5M!#IA$PQ=^!&1G4!,[q'@i!uE$SAW!uH%4g!uH35Q1Nf0!uG+!&V|%O1SAX!uJ-!vV$Q!#JR%5qQ!sv=4!,F|+!#J6-!$\6~!$\6~!$\6ih!#xTF!$~a+AZ!#Id\=m!xg$r!#I\~!#I\p4gQA!$[9~!$[9~!#O@,!%fbD4g!#I\~!#I\W!%Vx%]Q?@!#Dx~!#Dx~!#Dx%AZ!#D@L@t!#D8~!#D8h!1i&3!#D2$[!#D26!sG%!#D4$\!#D4&[O2SA]!#:h%!s<'@i!#D+$^Q97QA\QA]!sB,!t7'!#D-$_!#D-%\!#D-L[QA_!#D-a!tP$!tU%!,xD%!0oF$!#D46^!#D4~!#D4~!#D48!%hAH!$Jm'!#Cbaf0!#CW+@{!#CL~!#CL~!&Gf85Q!&GH$@}!#CS,!#@98Q?BO1Q!#@z/!#CF3N!#CF6O!#CF=OO3SA`!#CF+`!#CF5P!#CF$TQ=]!$1B8QO2SAa!#El$A1!#en1Q!#hZ%b!#Ew8aO1SAc!#B^-d!$15~!$15~!$15~!$15>!wE$eO3SA!%rr'Ag!#qAF!$0tq!%&`$26QA;!#f6~!#f6qbQAd!#f6~!#f6~!x9$eQ5`QA6!#f6Cb!#f6~!#f6Ya!#f6~!#f6~!#f60g!#f6^!}u$h!#f6~!#f6~!#f6~!#f6~!#f60f!#f6%i!#f6]h!#f6~!#f6qa!#f62a!#I&%j!#f68a!#I$%k!#I$&jO2SAl!#I$%k!#ej,a!#f6,mQ97QAkQAl!sJ3!#I-$n!#I-%k!#I-LjQAn!#f6caQA!&5m&Aa!#I$9m!#f6~!#f6~!#f6Vf!#f6Ti!#f6oQO2SAo!#f60o!#f6%pO!$0g~!$0g~!$0g7!ua$!';'%AF!#fA-!#GH9q!#fA+F!#BC$!#fA?R!#Iy6S!#Iy=SO3SA!&21+A!&216T!#Iy$XQ=\!#Iy8UO2SA!'Dw%!/$h'kO2SAt!#J-1U!s>&u!ud9sO1SAv!#J--w!#J-~!#J-~!#J-~!#J->!wR$xO3SAy!#J-'z!#;MF!si+!wh%{O3SA|!#JGu!to$!$]3'f2!0~[$!#JQ~!#JQpuQAw!#JQ~!#JQ~Q2PQAxQ5`QA{!#JQCu!#JQ~!#JQYs!#JQ~!#JQ~!#JQ0z!#JQ^!|O$!&21~!&21~!&21~!&21~!&210Ay!#JQ$B!&21]A!&21~!&21qAs!#JQ2s!#JQ$B!&218As!#JQ$B!&1O&B1O2SB!&21%!s<+!so%!#JQ'B4Q97QB2QB3!sJ3?eO2SB!&21%B!&21LB1QB!&21cAsQAs!#JQ&s!#JQ8B!&21~!&21~!&21VAy!#JQSB!&21o=UO2SB!&210B!&21%B!&21~!&21~!&218!ua%!&21/!#Ag,Q25Q!#Gs9B!&21+2k!sm$!#JY@V!#JY6W!#JY=WO3SB!&21+B!&216X!#JY$[!+XC%!uR+@j!#Lr%s!#J?1B!ug&:!$z<8jO1SB;!#J?,B<!#J?~!#J?~!#J?~!#J?-@q!#I~&B=!~5G!#Iek@!#Ox%A}!#IT~!#ITpB:QB!&q=~!&q=~!x2$@pQ5`QAx!#ITBB:!#IT~!#ITX@j!#IT~!#IT~!#IT/B=!#IT^BO2SB>!#IT~!#IT~!#IT~!#IT~!#IT/@q!#IT%?!#IT\B>!#IT~!#ITp@j!%BI2j!#IT%@!#IT7@j!#IT%A!#IT&@O2SB!,ld%!s<+!so%!#IT+CQ97QBAQBB!sJ3!#IT$D!#IT%A!#ITL@QBD!%BIcjQ@j!%BI&j!#IT9C!#IT~!#IT~!#ITU!%Y|$!#ITP?!#IToBO2SBE!#IT0E!#IT%F!#IT~!#IT~!#IT1@~!#AT$B8!#G$,!#Fu:~!#lt+U!v=$!#IA@Y!#IA6Z!#IA=ZO3SBG!#IA+G!#IA5[e!+no9!s$'g04?VSBH!t1/!+g5$!t4$O2SBIQ<wQ7HQBIQ<y!s/'{!s/&=2!s/'6!s/'<!s/'@!s/'D!s/'I!s/'L!s/'O!s/'S!s/'W!s/'ZQ5OQBIO1SBJ!+UU6!s$'SBKO4SBLeQBLQ7CQ:v!s%$wQ2PO2SBMQ9DO2SBNQBNQ:vQ!s7$p-0f0!sM+p-0f1g04@eSBO!0QP%:yQ1=Q9DQ!/1N'!+Xw$;!+Xw~!+XwZ9O!+XwN9!+Xw'9!+Xw'9!+Xw-9!+Xw,f1O2f0O2O1f!/h%$3H1si3I1kn200112S00012113H13Ii3J1a!s?%3J!s?&2S12UpB013JSBPQ:y!wI%Q:y!wD%!+X:$O4!0%s+SBQ!xs$N!sS7vQ<}O!%I4$SBR!sN?4L!sN+S!sN?=9!sN+T!sN=jQ1^O4Q4VO4SBU!tF@X!sv+V!sN@_!sN+!{[%NQ!s/+!tw9>!sW+X!sWH1r!sW+Y!t#@F!sN+Z!sN@G!sN+[!sN?2:!sN+\!sv@Q!sN+]!sN@U!sN+^!sN@B!sN+_Q5OQBNO1SB`O3SBaO3SBbO3SBcO3SBdO3SBeO3SBfO3SBgO3SBhO3SBiO3SBjO3SBkO3SBlO3SBmO3SBnO3SBoO3SBpg04B0SBq!#31%6LQ6OQ1i!'C{'8x!{2+1SBrfC!#@8%Br!#XF~!#XFF!#Q^`!'Cu$<3!#Q^B2!'GM,!'Fp&!#Qp~!#QpM!+=z&gO2Q!+LX&!+=w-g!1Pc$!/Ph&gO2SB!+Hj,!+=t'gO2!+LP/Bs!#HZ$Bs!+LP/!+=v'!t>$!+L;,!sV%6QB!+HQ0!+=p'!sV$!+K\&6K!+=m,!+=j'!sI0Bs!+=g-!sX$P!t'$PQ=oQ=sQ=uQ=vQ=xQ=zQ=|Q=}Q>0Q!+LO4!1Sd%!v:+!s7$!v9+N!v9$!sK'SBt!v80!sc+!v70t!v7&t!v73!t:,!v6/!'8p%Bt!v63!sU,!v5+N!v51!sH5BtQ6M!v3,N!s:&2PQ>2Q>6Q>7Q>8Q>9Q>;Q><Q>=Q>>Q!+Kj1>@Q>BQ>CQ>DQ>EQ>FQ>GQ>HQ>IQ!+Hk1>KQ>OQ>PQ>RQ>SQ>UQ>VQ>WQ>XQ!+E@1>ZQ>\Q>]Q>^Q>_Q>`Q>aQ>bQ>cQ!+Bi0Q>fQ>gQ>hQ>iQ>jQ>kQ>lQ>mQ>oQ>pf]Q>nO!0KR&2:fX!#HK$X!w1&fe!sF2`!sF%`!sF&!#3n/!#4--!#3zE!,`^B!,?%&!+AE'!+?M+P!+?j'!+AY-!sF+!+@o&!+@q-!+@X'!/y_%SO2SBu!+B>1Q>!s8'>yQ>z!#A6,!+@<%!t`2!-j4+R!tr3;rO3Q!+BH4!+B/4Bu!uC,!su';XQ!+A^&!+A`5!/z5@!+AH&!-j_&!-jj$!#7K$O4!-iP0!-ja;!sa&Z!sa5!sO8;[!-jN2!,tM3!t0:]!tk>3!-8CJ!s=9!+AiKb!+Ai;3e!+:]$!,of$9O2SBv!+>+d9l!t_A?0Q8GQ!+h/'!+A[[!+@mIg04CASBwQ!#^H'9!0YQ$Q<3O3!+A059rO3Q?0!+Dg~!+Dg111Q3YO1O2SBx!#WFGBx!va~!va5!vV-P!vQ88fO3QBx!vQ~!vQ33ZO2SB!$=c&Q9p!uz~!uz%!|V/?4QBy!udO!x;@v!+E_9!vAV=l!$A4+8fQ=kO3SBz!yjH!s[%Bz!{}%!sl+=l!s@'!|P$9r!0/R$<!#7d$!#vR-O!,OMz!-nJ0!#<EC!+G+'4!#Bw&rf9O2f5!+F;0:Q!+Yv$!#>#$!+Fx'4DQ1]f6!+FM$!'h]+!+G,'5!+F_%!+Gv,9zQ2>f9!sq41]f8!+Gk16O2f;!+H\6:!-nw$!sc+f:!s[,7!-A<%!s['!sG%;!+H$%!#b@&!+>t$SB{Q1]f9!s3&|O!$&@&B|!uD1!sN$Q4Df:f8!1o</2O!#zs4!s+G!#c8'!s+$!-owSf0Q2>fl!#Ev$!v2%^O2fCf^feflfBp,1Sf_fffmfHf=fdf<fkf;frp+03`!/}E/!#M4^v!s+$wi3K3H!zx%3Ki3L3H!+I3$3Li3M3H3!s@%Mi3N3H4!s@%Ni3O3H4!s@%Oi3P2r!+DE$Pi3Q2q!s2%Qi3R3H5!'^@$Ri3S3H4!+ES$Si3T3H4!|5$3T!sk'U3H4!+EU$Ui3V2r!+E3$Vi3W2q!s2%Wi3X3H4!t,%Xi3Y3H4!s@%Yi3Z3H4!+EZ$Z!tr'[3H4!+GF$[pB212x!s+$yi3\3H4!tf%\i3]3H!+Gy$3]i3^3H3!tf%^!s+$Mi3_3H3!tf%_!sf$~!s2$0i3`3H!+Kz$3`i3a3H!+L@$3ai3b3H!+In$3b!s+$Li3c3H!+M;$3c!s+$!s_%6i3d3H!+Me$3di3e3H2!tZ%ei3f3H!#3Q$3f!s+$Ki3g3H!+N~$3g!s+$;!s+$!xy%z!s+${!s+$!+L5%!s+$}!sJ$!y,$3!yE$!tV&!x9%!+Ke%!s2$4O:Q!#cyC6!#cy~!#cyZ4O!#cyN4!#cy'4!#cy'4!#cy-4!,W$-B}!0ek8O2SB~eQ!s&&SC0Q7CQBNQBPQBRQBoQ!#[Y&!v9%3f!+'>%:3!2YS$!#[M%:3O2SC1Q?]!#},~!#},d!#@RVbQ5`Q!+6o+C2!#GSA!+#'$!'n$+!#}DD25!,m3$?kO2SC3Q26Q?l!#t2$3fO2SC4!#80%!2?N+!0p3~!0p3O!|y>B}!+Lz$C5!'l3%Q4]!z0$C6eQ!s&&SC7!z0-SQBn!z06t!z00!y}~!y}~!y}J!'i3'C!&3BA!'Y|%!y}W@6O2SC9Q26Q@7Q!ys~!ys|C5!'OB%!yh+:eQ!s&&SC;!yh-TQBm!yh5!'AB$!yh~!yh~!yhR!'L?+C<!yhBJ!yh]PO2SC=!yh$Q!yh~!yh~5!'2B%!yh+>eQ!s&&SC?!yh-UQBl!yh-!1@\&Q4VQ8yf!$Sf&8y!#o~~!#o~~!#o~-!$jg$3NO2SC@!#QJ'!#p1D3N!1;=~!1;=b!~4~!~4h!10TB!#V'%QQC@!#UN$!10_R8T!#Pq%8S!wq$!10S~!10Sb!#?FAjO2!0LW-O2SCAeQ!s&&SCB!}o-VQBk!#8Y44Y!#8Y~!#8Y~!#8YS!$uv14XO2O3SCC!#\[MCCQ>}!#\[%!#8wV!'i?$XO2SC!//y&]QC!&3D$!#?p~!#?p~!0?x,O2SCEeQ!s&'!z:,WQBj!z:6`!z:~!z:~!z:f_!z:%F!z:OF!z:g_O2SC!'dt'QCG!z:~!z:~!z:'_!z:0HeQ!s&&SCI!z=1iQ!s80XQBh!#G>5V!#G>~!#G>~!#G>T!'H}'CJ!#G>A_!#G>\eO2SCKQ26Q@f!#G>~!#G>~!'/Y$!yz+LeQ!s&'!yw0g!yw1YQBf!yw6i!yw~!yw~!ywW!'+v'CM!ywBu!yw]{O2SCN!yw$|!yw~!yw~!51\$!yw-OeQ!s&'!ye,ZQBe!ye5!&]&$!ye~!ye~!yeR!&g|+CP!sVA!&Xg%!yeWADO2SCQQ26QAE!#4^~!#4^~!&N&$!ye+ReQ!s&'!ye,[QBd!ye62!ye~!ye~!yeW!&K]'CS!yeBN!ye]TO2SCT!ye$U!ye~!ye~5!&2N%!ye+UeQ!s&'!ye,\QBc!&1L1!sx7f0!so+!vK$Q!zA4!s-%!#J3~!#J3~!#J3S!3;j'CV!#;iAn!zC[f0O2SCWQ26Q@{!zB~!zBe!%uo1!zQ>!&7X$!zQ+XeQ!s&'!zQ,]QBb!#585a!#58~!#58~!#58T!%rf'C!sVB!%cw%!#58WoO2SCZQ26QAp!#58~!#58~!%YE$!ye+[eQ!s&'!ye,^QBa!ye6s!ye~!ye~!yeW!%VE'C!'r=AB!#w@\B6O2SC]Q26QB!#w@~!#w@~!%<Q%!ye+^eQ!s&'!ye,_QB`!#P+5j!#P+~!#P+~!#P+T!%:+'C_!yeB?!ye]EO2SC`!ye$F!ye~!ye~5!$xu%!ye+aeQ!s&':O!ye%O2SCb!0n00!s$7g04CdSCc!t8&B}!$jU%BQQBpO3SCdO3SCeeQCeQ5FQ5Q!$jJ$CfQCd!,cd$Cfg04E0SCgQ1}g04F=SChQ4R!s%~!s%Y81O1SC!2L&$!s$~SCjQ5jQ7HQ35Q7p!s/,5OQ35!$9|$SCkQ7HQ1?Q:wO1Q8ZQ:w!1vB,Cl!sD582O2SCm!s]6j!$]H$!sU28!$\:$!s<&O1SCn!$;:&SCog04GXSCpQ32Q:zQ<Tg04HjSCqQ!$=V~!$=VV5O!$=V?O2SCrQBKO5O7Q!zk%sdQCsg04IJSCtp,2fxQ1}QChQCjQCkQCo!uh%QBKp+038!ue~!ueV6!ueASCuQ7I!$@>+6O!$@>&!s0$C!s0'!$@>'6!zS$4SCvQ7KQ32!2R[$37Q34g04J[SC!z7$38O1SCxQ7H!yi$Q!2IS%!s4%j!s/'v!sF-UO1SCy!s7-VO1SCz!s7-ZO1SC{!s7-[O1SC|!s7-\O1SC}!s7'!0om$!2G:&40!{q%~!0ou+!sO088!s?:!2G|+IQ12Q<~!{d$D!su%D1!0pl,D!s_:=>!sR%3!sR/4!sR+g04KjSD5Q1fQD3O2!1Hx$D6!ss,!sB%!sv,F!sv%7!sR+8!sR<!-Vb+1Q44!#3Z'D9!si%:!si+;!si&8!u;+QQ7YO1SD<!s7-ZO1SD=!sQ'!tE'C~!uo0D:!vi8!t^'4^O1SD!v2$!sD&:p!s/&D7!v`:Q!t}%?!wj:D7!s?4D:!s/'?!u6-e!zD,QQ7f!s4+:q!s=-h!|B%:w!|B,SD@!|M7!s$GSDAQ7Hg04M8SDBg04NDSDC!-U0%4]QD;!-_r$DBQ!s=&U!s=$8!s=3Q!s=$2!s=22:!s=$6!sT3G!s=$4!s=3F!s=$1!s=21rQ!2PN$!yT%88!y,&!sd3>!sd$3!s=39!sd$l!s=24LQ4]!0vW'!s=+<}!s=$sO4Q5OQDB!w''SDD!vY5EQCiQ!-v92iQ1!4Ob]43O1!s$GSDFO1SDG!-dX47uQ!s=8y!s=9z!s=9{!s=9|!s=9}!s=/!-y''!-xr'<RQ!-g?4!vD%DF!uD%H!s|54!%+f%!sB8T!s=9U!s=9V!s=9Z!s=9[!s=9\!s=9]!s=87R!s=9S!s=9!uE97!uE97!uE97W!s=9X!s=9Y!s=9!v297!v297!v297!v2:^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=%!/%38!s$cSDI!t?$tQ<v!s/&7w!s/'t!s/&=1!s/'5!s/';!s/'?!s/'C!s/'H!s/'K!s/'N!s/'R!s/'V!s/'YQ5OQ<t!#Eu93SD!%E'%Q7!%Fm&<tO2SDKQ!-g_$!tu&w!#6^%KO1SDLO3QDJ!sX&BNQ:wO2SDMQ:y!s4%QBW!1-i$7HQ!s=0VQ7j!s=6UQ82!s=6Q!2ee+!tJ$M!#Kd%DN!u%$9SDOQ:V!#P%%5FQ:vg04OPSDPQ5Q!1>4$2SDQQ:yQ!s9,Q!s[$O4SDR!#P/$DQg04P_SDS!#HV+5!#HY&!#KI,Q!#KD$CuO2SDTQBKO5SDUQ!1?F&8QDRO3dQ5kg04QfSDVQ16f0O1Q16!5U1$!14d$6f2O1f1f0!1B['3`f3!5ac$`f3f!3\a$DW!$m\-Q3`!5MN%!s/$!/|[$!ss%3O1!sA$!-L1&DXQDW!sB&4O1!t$$!sB&g04RD!5Sq%3f0n20!%M=&12!s-%0i3h2b2pB013hi3i2b1!s2$ipB012USDYQ!uM4DXpB113h!s+$ipB1!sO$Zf0Q1<Q33Q1NQ32O1SD[!$M<%32!2H''3`!sK%!uO$Q1<QD[O2O3d!2US%}SD\f6f5f4f3f2Q8`QCfQCd!s+$!#Uh&!$fY$9!$fY~!$fYZ7O!$fYN7!#MA'7!#MA'7!#MA-!3m8$!$fY%D]f0O3i3j1l!wh$jSD^f1QCg!{&6DUO7f0O6ON!2z#,5g04RhSD_QD]g04T3SD`QDOO1SDa!zZ$25Q16Q15O1SD!&B~%g04U=SDcf0g04VJSDdg04WXQ:zg04XfO2SDeQDaO2O2Q7pO3SDfQ!1Di&!z~%SDg!1Du%;!{O'!4?t+13A!tf%YoSDi!%T8%8QD]QDOO4!2{v939!#PA%8!2{v$Dj!sC'f0Q!1>[$!uW$[9SDk!uW&lO2O1g04\ASDmQD]!se$g04]NSDn!sJ&oO3!sw$O!4K+%!{h$2O!3w@-5QD_!z>&:!z>~!z>\8!z>P8!z>+8!z>+8!z>/8!z>0pQ!y>,DbQ!xX+!xO+<!xO'q!xO2Q!xJ+9QDp!xJ@:!xJ&9!xJ&r!xJ5pQ!x=%QDmQDp!s|&!x'9!3&eN3<!tI&;!tI&s!3&eU3:!3&eW3:!w0$!3&e53<!3&e;3<!3&e5!sp$!3&e?Dt!v<&!3&e0!{E2<!{E~!{E\:!{EP:!{E+:!{E+:!{E/:!{E0u!{EC>!{E'v!{E<;QDu!{E5Ds!{'5u!{'/u!sb&!{'3!wX0=!wX~!wX\;!wXP;!wX+;!wX+;!wX/;!wX0wQDaf1!wX51G!#Ak$!w^&?!w^'x!w^<<QDw!#3}?=!~Z&<!~Z&y!wx+1!wx'w!wx/w!s|&!wx1!#3uO@!tA&?!tA&!3^gV3>!#3uX>!#3u;@!#3u<@!#3u6>!#3uC!3^g8!{=+?!{=~!{=\=!{=P=!{=+=!{=+=!{=/=!{=0|QDaf3!{=86!{=-B!{='}!{=<?!vb&@!vb~!vb\>!vbP>!vb+>!vb+>!vb/>!vb0~!#6d5z!}j+4!}j'~!}j/~!vQ%!}j4!wL47!wL-C!wL&E0!wL<@!wL&A!wL~!wL\?!wLP?!wL+?!wL+?!wL/?!wL/E1!#6R?A!#57%@!#57$E2!wf+5!wf&E1!wf-E1!sS%!wf0!#6POD!t?&C!t?&!3_}V3B!#6PXB!#6P;D!#6P<D!#6P6B!#6PBE!3_}8!{'29!{'-E!{''5!{'<C!{'&D!{'~!{'\B!{'PB!{'+B!{'+B!{'/B!{'06!{'5E3!zi+8!zi'6!zi/6!vQ%!zi2!vm-D!vm&E!vm~!vm\C!vmPC!vm+C!vm+C!vm/C!vm07!~r@E!}Y&D!}Y&8!w/+9!w/'7!w//!t~$D!w//!~pPH!t=&G!t=&!3a4V3F!~pYF!~p<H!~p=H!~p7F!~pD!3a48!zL+F!zL&G!zL~!zL\E!zLPE!zL+E!zL+E!zL/E!zL0;!~;69!z2+<Q!1y'-H!v<~!v<\F!v<PF!v<+F!v<+F!v</F!v<0<!|y/<!y8%!|y0!|d9I!|d&H!|d&=!vo+=!{e$8O1SE>g04^WSE?Q!s%@!sn%?Mg04__SE@Q4]Q1pO2SEAO3Q?wQ!s9&sO2SEBO3Q@?!s9'_O2SECO3SEDQ@X!s<'!303$=>O2SEEO2SEFO3Q@l!sE+!28,%1gO2!1W=$EGO2SEHO3QA4!sk1D0O2SEIO2SEJO3QAJ!sk,1dQEE!sk&WO2SEKO2SELO3!yh$lO1SEM!tA0!sT+!tA$NO2SEOO3QAc!sz1I!sz/PO2SEQO3QAv!u51!uZ&FO2SER!s~/SO2SETO3QB;!sX7D9O2SEU!sX/VO2SEW!xa+SEX!&Di+!|C/!xR2!|C+I!|C~!|C\G!|CPG!|C+G!|C+G!|C/G!|C0YQCx!|C+Y!z~%DE!|CDJ!|C&I!|C&Z!vo+>QE>Q!|6GIQ?MQ!{~+!{s'!{h$[!{h$!{Q'!{3'!zt'LO3SE\QEMQ!z3+!ym'!yC'!xq,!#9\$ef0O1QEXg04`\Q2PQ8l!wV$!uS9!40Q%3!40Q%E]!uS+?!uSKJ!uS=^!uSC!$eJ&!uTH012Q!$M-%!'V`0!{U/!wd?\!'oq,!t@FQDYQ!#us'9QE!3>p&38!#uk29!#uk'E>!#uk/!#IL&H!sM$8!7$2&<!sj$dO3SE_QE>O3Q8`Q1=QE>Q1=!wq;M!wq&L!wq&`!u`+Af0!wpHL!wp'SEa!ws'SEb!wv,c!wv'SEd!wy'SEe!w|'SEf!zT,g!vk2SEh!vn'SEi!vq'SEj!vt'SEk!vw&i3k1bpB013k!4We%!x42!ul-L!ul&K!ul&l!ul+@!w[$!umFK!um,m!um,n!um,o!zeF!yNNg04a8SEp!#FlL!476%3!476$!#FiV!473X3MO1O1SEq!#Fl7!476<3!47663!476B!#Fi2SErfAQEp!v=DN!v=&M!xr&!#k\+B!4^;+!vQTLO9SEt!vT,!#T/'B!2C~$Eu!6jf/Ev!sK3AO2SEw!2C~$Ex!sD3CO2SEy!2Ao$Ez!sD3GO2SE{!2C\$E|!sD3JO2SE}!wm,L!wm%~!wR/!sP%L!#V%'N!s3$SF0!sK5O!sK/OO2SF1!x%2LO1O2SF2!v+$!6i`,C!ss%!6i[%CO2Q!6iA$!xQCQEkQ:X!#7@0!#4^,!}p$k!w}SQEk!~,$O9SF!te%!6k7$!sq$!6p/+F4!uv0A!x<%F5!x<0F6!sK3AO2SF7!x<%F8!sD3CO2SF9!x<%F:!sD3GO2SF;!x<%F<!sD3JO2SF=!x<,K!x<$F>O3SF?!sS3!x?,M!}5&SF@!sK3O!sK/!}?$SFA!x?0K!x?%B!x?3BO3SFC!xB-BO2SFD!vi,!#6NEM!#>/2SFE!#6K'FF!#9:'FG!#9:'FH!#9:'FI!#9:'FJ!#9:2FK!#9:'FL!#9:'FM!#9:'FNQ!6pf,F!{3$P!zN'SFQO2SFRO2SFSO2SFTO2SFUO2SFVO2SFWO2SFXO2SFYO2f0Q:XQF3QFYg04aRSFZ!zBFp,!5vv4!5Ks-!5K7AQEj!wd$Q@jQEWQ!tA~!tA-i!tA%AsQET!tA~!tA/h!tA&aQEQ!tA~!tA/g!tA$!{+&O!tC~!tC/f!u^&2QEL!tA~!tA/e!tA&1QEJ!tA~!tA/d!zr&iQEH!tA~!tA/c!tA&VQEF!tA~!tA/b!tA&;QEC!tA~!tA/a!tA%?tQEB!tA~!tA,p+03L!tC&HQEAp+03Jp+03IQ8`Q9DQ4]!s+$@Q25!+-E+H!%ST'?H!3JJ'SF[QAtO2O2!sU+!-og$!sS%F[Q?J!sD2t!sD0uO!#wk%!'eQ%!sA,@<!#?61U!$y[~!$y[c!3an:!$yr8!&#EHA|!$yE+!t-Q!t'APQ!&$z-!tXG?S!tXyz!tXU}!$|Q,!tAV!'g#$!tAP@E!tA+!s$%!$}rD!{U%!&'k02kO2SF\!{u2kQ?k!{Z%!sN'=0O2SF]!sN1@6!sN54O2SF^!|O/o!sK5:O2SF_!|Y/!%#@~!%#@WQCqQ1@QEAO2g04c2SF`!#gn&O6SFaOF!#4KC!-pm'Q?t!#4K,b!#4K7!sS&Fb!#4K7!sD-!#4K2!sA,!#4K~!#4K~!#4KH!&,kG!#4K~!&/H+!tXG!#4K~!tXR!#4Kh!tAO!#4K\!&29&!#4A5@6!{P%@7Q!#475!sD/!#4,1!sA/!#3{~!#3{lBO2Q!#3v%sO2SFcO6SFd!#3yD!-Z5+Q@;!#3y,e!#3y6!sS'Fe!#3y6!sD/!#3y1!sA-!#3y~!#3y~!#3yH!&3|G!#3y~!&5Y+!tXG!#3y~!tXR!#3yg!tAP!#3y\!&8J&!#3y6P!#3@%Q!#3y7!sD-!#3y2!sA-!#3y~!#3ylC!#3y+_O2SFfO6SFg!#3yEV!#3y+V!#3y,h!#3y7!sS&Fh!#3y7!sD-!#3y2!sA,!#3y~!#3y~!#3yH!%x_G!#3y~!%z<+!tXG!#3y~!tXR!#3yh!tAO!#3y\!%},&!#3y6e!#3@%f!#3y7!sD-!#3y2!sA-!#3y~!#3ylF!#3y'EEO2SFiO6!#3vE!0em+@i!#3v,j!#3v7!sS&Fj!#3v7!sD-!#3v2!sA,!#3v~!#3v~!#3vH!%~^G!#3v~!&$;+!tXG!#3v~!tXR!#3vh!tAO!#3v\!&'+&!#3v6{!#3=%|!#3v7!sD-!#3v2!sA-!#3v~!#3vlH!#3v+GO2SFk!#3vF!,nb+QA1!#3v,l!#3v6!sS'Fl!#3v6!sD/!#3v1!sA-!#3v~!#3v~!#3vH!&+oG!#3v~!&-L+!tXG!#3v~!tXR!#3vg!tAP!#3v\!&1=&!#3v5A!&MS%AE!#3v6!sD/!#3v1!sA/!#3v~!#3vlJ!#3v+IO2SFm!#3vG2!#3v+2!#3v,n!#3v7!sS&Fn!#3v7!sD-!#3v2!sA,!#3v~!#3v~!#3vH!&3$G!#3v~!&4]+!tXG!#3v~!tXR!#3vh!tAO!#3v\!&7N&!#3v6T!#3=%U!#3v7!sD-!#3v2!sA-!#3v~!#3vlL!#3v+KO2SFo!#3vE!u=%!#3x%!#40$!#3z+p!#3z5!sW-Fp!#3|5!sF2!#3~0!sC1!#4$~!#4$~!#4$H!&8eG!#4$~!1xG-!tXE!#4$~!tXR!#4$g!tAP!#4$\!&=4&!#4$4f!4os%@{!#4#5!sC/!#3~0!s@/!#3}~!#3}lO!#3}+NO2SFq!#@uG!,35%!+sU$!#3y+r!#@u7!sS&Fr!#@u7!sD-!#@u2!sA,!#3s~!#3s~!#3sH!{yCi!#@u~!#@u$!+-'H!tX%!#@u~!tXR!#@uh!tAO!#3s\!&C3&!#@u6o!#@<%p!#@u7!sD-!#@u2!sA-!#3v~!#3vlQ!#3v+PO2SFs!#3vG!+u2'QAs!#3v,t!#3v7!sS&Ft!#3v7!sD-!#3v2!sA,!#3v~!#3v~!#3vH!&DvG!#3v~!&FS+!tXG!#3v~!tXR!#3vh!tAO!#3v\!&ID&!#3v5B!$5j%B!$6K7!sD/!#3v1!sA/!#3v~!#3vlT!#3v+SO2SFu!#tUGj!#3v'@j!#3v,v!#tU7!sS&Fv!#tU7!sD-!#tU2!sA,!#3v~!#3v~!#3vH!&K/G!#tU~!&Ld+!tXG!#tU~!tXR!#tUh!tAO!#3v\!&OU&!#3v6E!#3=%F!#3v7!sD-!#3v2!sA-!#3v~!#3vlW!#3v+VO2SFwO6OFQ:XQF4QFXQ:X!76n$QEk!']#%1!7\i$!s=-t!s=$sO5SFxQ4vO2g04dHSFyQE!8/-%<}Q=BQ1pQEWQFyQEi!s=,U!s=$T!s=$h!s=,Q!s=$Qg04ejSFzQEg!sB+1!$hf$yQEf!sV,G!s=$L!s=$e!s=,F!s=$J!s=$d!sh,r!s=$H!s=$c!sT,>!s=$F!s=$b!s=,9!s=$C!s=$a!s=+4L!s=$Bg04gMSF{!$aI$!ts,p+01bp+01aQ5kO7!s5-FcQ5kO;!s8/f!s84i!s84k!s84m!s84o!s84qQ5kO:!s8/s!sJ4u!s84w!s8$!xu$xQ4vQ!x:-4L!x:$s!x:24L!x:$s!x:24L!x:$sQEQQ!x5-4L!s:$!x504L!x5$s!x524L!x5$s!x524L!x5$s!x524L!x5$s!x524L!x5$s!x5${!x5+!tU$p!wo=!w]~!w]_!+S]$!$}M-!&2t$2PQ2PO2SF|Q!4:_$2P!zJ%!&2F$!s=/!up$O4Q5OQF|O1SF}O3O3SF~O3eQF4e!xi$6QFW!%5h%!${l'?O2!s6$FQ1=f0!$~J-pB013kSG0p+03GQF5f9Q3?Q5FQ35QDcQ3?Q7HQDb!8lr,3O1!4F~$G1!sB&:e!sK4k!sK+2!sB4x!sB+3!sB4O!sB&!s?4Z!s?;a!s?:3}!s?13J!t|'b!sQ4Y!t`+4!t-4y!sB+5!s^4d!sB+6!sB0=U!s=&7!tB'\!s/'_!sk39e!sk+8!ty'GQ5OQDbO1O3SG9!%CS6!s$1SG!7nM$G;O2O6!xu$8QFV!xu3A!xu2X!xn,<p+03FQF7f9Q3A!xn-AQ!t&'=!t&+:QFU!t&3C!t&2|!t&,>p+03AQF9f9Q3C!t&-C!t&+?!t&+<QFTg04hoSG@Q1=QF;!%HG/M!%HG~!%HGZKO!%HGNK!%HG'K!%HG'K!%HG-K!%HG-GAg04iMSGBQD!%0;%GCO2O1Q1jf=Q!%Ik$!%/D$jO2SGDO6QF<!wd'j!wZ0j!wZ,EQGDQE{f0O6i3l2AxpB213l!wI$?QFSQ!wD&!%Le&GAQ!tP&JO2!tM$F>f=Q3J!tM+F>O2SGFO6QF?!%Bp&~!tM/Eq!tM'!sX&E~O2QE}f0O6!tL-@QFRf9Q3L!y?-L!y?&O2!sI$AQFQf9Q3O!sI-O!sI,FB!sL$CQFPQ:XQ!%9r$!%9Z3G6O2SGGQ1NQERO1SGHO3SGI!sL2:_O2SGJ!sL$UO1SG!}_$L!sr38O2SGMQ1N!%Q\'QO2SGNO1SGOO3SGP!s~3bO2SGQ!sX-40O2SG!tX$SO3SGT!t235O2SGU!sX-D>O2O1SGVO3SGW!t/3\O2SGX!sU%Q1dQ!%S9'W!s\%YO3SGZ!t334O2SG[!s\-U!s\1\O3SG]!s\37O2SG^!s\,GN!s\1_O3SG`!tm0eO2SGa!sY-!tm2bO3SGcO2SGdO2SG!sU$fO2SGgO2SGhO2SGiO2SG!{[$kO2!#4>/N!#;9$!#:t$HQEuf:Q3?Q!#5u+ExQGk!sY3AO2Q!#5_$GQEwf:Q3AQ!#5L+GIQGj!{}&!yM%!#4C'N!#4C~!#4CZL!#4COL!#4C'L!#4C'L!#4C-L!#4C/l!~l&G6!~l&GHf>QG6!~l+GHO2SGmO6QGI!w-&GH!~l/GH!~l+GmQ1GfC!ss$!~k1GLQGi!w:'J!#49&!tK':_!tK'Kf>Q:_!tK,KO2SGnO6QGL!tK'K!tK0K!tK,n!tK%:_!tK4PQGh!tK'M!tK3G8!tK'Of>QG8!tK,OO2SGoO6QGP!tK'O!tK0O!tK,o!up&8!tK4TQGg!tK'Q!up4b!tK'Sf>Q:b!tK,SO2SGpO6QGT!tK'S!tK0S!tK,p!up&b!tK4WQGf!tK'U!up45!tK'Vf>QG5!tK,VO2SGqO6QG!#EX&GV!tK0V!tK,q!up&5!tK4ZQGe!tK'X!up4\!tK'Yf>Q:\!tK,YO2SGrO6QGZ!tK'Y!tK0Y!tK,r!up&\!tK4]QGd!tK'[!up44!tK'\f>QG4!tK,\O2SGsO6QG]!tK'\!tK0\!tK,s!up&4!tK4`QGc!tK'^!tK47!tK'_f>QG7!tK,_O2SGtO6QG`!tK'_!tK0_!tK,t!tK&7!tK0!tB&a!w44e!tB'bf>Q:e!tB,bO2SGuO6QGc!tB'b!tB0b!tB,u!w4&e!tB/!+yP4O4QFC!#L2$DQFOQ!4mg,fBQG1O2SGvQ1Np!%F?&Gw!#9~22O2SGx!#9K+!%ih'!#9K%yO3SGzQ25QEzQE|O2SG{O2!uu'v!w94!+D-$1!tC+f>QG1!#BO+!tY'2SG|O6QGw!#9H&!s?&!v//!u-,!v5'|!wQ&1!xv4zQG{!tc'x!tc42!wZ'yf>QG2!wZ,yO2SG}O6QGz!wZ'y!wZ0y!tK,}!tK&2!tK3!v7$!#;`2CO2Q!#I=$BQEyf:Q3CQ!#I&%!tu%E{!tu-!#Eu'>!#Eu$GDO6!s{-jQ!#ET$!tO$3G!y'5QFD!xu$!#]C$FN!'Bv%EP!#]Z-FN!'X-%EIO5SG~!s@12!$:A%5SH0!s@0!'fB$EEO5SH1!s@1;Q!$nX$5SH!2i?$SH3O2SH4O2SH5O2QFyQFM!#=k$=QQ=BQEP!#YF%FL!s=,U!s=$TQF{QFK!s=+EPp+01cp+01b!#WX'!s5&!#V2,!s8'!#Zi+G~QH5!tI0F!tI$I!tI3F!tI$I!#Zi%!tI+F!tL$I!#Zi%FJ!s=+EI!#Zi%FI!sQ,G!s=$L!u3$H!sQ-!u3>o!u34!#Xu+!s8's!sJ4!ui?H0QH4!ui0G!ui$K!ui3G!ui$K!ui3G!ui$K!ui3G!s:$O!uR$I!s:-!uR>!u@d1QH3!u@0>!u@$E!u@3>!u@$E!u@3>!u@$E!u@3>!s:$!x'1>!uC$E!#_n%!x'+>!x-$E!#_n%FG!s=+1r!s=$H!v,$F!t#-!v,>k!ua4m!s84!x}v2!#cS%!vc+9Q=BQ1_!vc39Q=U!s=$!vc19Q=Q!s=$!vc19!s:$!vc19Q=G!s=$!vc19Q=F!s=$!vc19Q1r!s=$H!s=$F!sT,>!s=$F!vz$E!t>-!vz>i!ux4!w4~!w4;!,7a-!#c0'FNQ!#bf1=QQEP!#b}4=FQEI!s=6GQEK!s=6>QEE!s=69Q1_O4Q!#cb$!s$'eQFOeO4O4i3m2_HpB013m!#?%6!u0$!&5B$ErO2ei3n3HmspB213!,>7$!+RJ$ni3o4__r!+Sp$o!sw$ni3p4Hinv!s4$p!1?Q$n211100001012!s/$0!%~h$}i3q3Hfr!sS$q!sSEr2HR!sR$r!sRC!s+$!9C/%n20!sL-!&n=$i3s1e!u-$si3t5Hacc!uW%ti3u4Hac!uK%ui3v4Hsok!s4$vi3w3Hf!+Vk$wi3x3Hv!s3%xi3y5Hpin!sk%yi3z4Hsc!+Vo$zi3{3Hs!sx%{!u6$!&oP$2!u<A32!s+$3!sLB3!ub$v!v0B!wW%4!srB4!s+$7!vV7!sL-7!s+$8!sLB8!s+$9!sLB!#z=$u!sLA2u!sR$:!srB:!s+$=!sLB=!s+$>!sLB>!s+$?!sLB?!tl$t!u4Bt!sR$@!srB@!s+$C!sLBC!s+$D!sLBD!s+$E!sLBE!tl$s!yPBs!sR$F!sL?213Fi3|2L!#GB$|f0O1Q!7gN'`O!'>g%65Q!7V=O!7U{0;!7U{&H6O4Q!7S[i6nQ!su%!7Pyh6p!su&!7N?h6r!su&!7K]h6t!su&!7H{h6v!su&!7FAh6x!su&!7C_h6z!su&!7@}h6|!su&!7>Ch6~!su%!7;ai71!su&2!su9!79#Q73!su&!76Eh75!su&!73ch77!su&!71%h79!su&!7-Gh7;!su&!7'eh7=!su&!7%'h7?!su&!6~Ih7A!su&!6{g=Q!6Pt+!6u+%!5La,rQ!6tE%vQ<}Q=:O3SH7O2SH8Q!5MF2oQ5jQ!6s/$85O4SH!6r;-H!s`$;O3SH<O3SH=Q!6S51H<Q!6RO-H8QH;!$BY~C!6Qc>!,b-E!6O=g!,';'?O!,&7'!s^B!sX'@D!+Th%!6OSL!s+$!6OK3!6O',Q!1|U&@HQ!6Ns@Q!6N^~!6N^/!tj%!6N#%!2,'$!$J1'8!14`$Q!6Mi8H8!6Mi2H!5x{/!6MdQ8sQ8wQ8|Q!6H+1Q8~Q92Q96Q!6@Fm9GQ9IQ9JQ!6?/Z!5os_!z?@bQ8GQ;^!z4&SH>!,4wC!|8,!60?$!'n}E>f0!&Q<$H?!6-@%=mQ2>f2!6,;812:!6O,'G!4[j,kO!27%-J!z%-!$Eo~!$Eo9!s+$!5_O29~eQ!6%Q/!#64+f}Q2>Q:2Q:1!{C69O4eQ!5^e-Q!5^\9H=O3O4SH@eQH@Q!5^W$!5^G'H9!#7m2H8Q!5]o&SHA!5]k5HAO4SHBeQHBQ!5P+':~Q;OQ!5Ah-!5=;7!57V~!57Vt!56N,!54YD!52aE!|e@gQ!54p/HC!su+!5'8p!s+$!5'05!s+$!44:0!vKQzQ9zQ!5%%~!5%%~!5%%:!67`0!5%%~!5%%y!4{u~!4{uw!4zp,!4yLE!}'D!|V/!4tA~!4tA7!s+$!4=d&!v#S26Q1]f6f7O2Q<4O2Q9xQ!4r&~!4r&~!4r&=!|p@!4r&~!4r&[!4\{-!4S[-!4;0-!4-p-!3zM~!3zM]Q!#DJW!#Cu,!4#hDQ2PQH?Q!4#G0!#C/3O!4t,~!4t,K!3sL<!3k_%Q!3hA%!3V0&Q!3U??H7!3Tm$HDO4SH!3P^$|Q25Q!3T%$!3SG$==!$&b%FO2SHGO2SHHO2SHIO2Q!2dm$HEQHIQ:XQ?IQ@=Q!2@Y~!2@Y~!2@Y'@F!->:Nf1!1;t+!yY/!->9~!->9M!&\H$?pQ@S!2X}+H7!2X}5H!0NF=HDO3SHJ!-39'HJ!-394HE!2dy&HHQ!2Y-'HGQ!2+O'HFQ!1a$'4vQ@U!{42Q!-3T3!-3I-H!-2k&!-3I@!-2Q0SHKO4SHLeQHL!+Bw,!-,<&!-+u'!-+V'!-+7'BUQB`O3SHMO3SHNO3SHOO3SHPQ!,It1HOQ!,B|1HNQ!,<L1HMQ!,5t2`QCBQ!+=g-Q!+=J7HPO3SHQO3SHReQHRQ5FQCfQHQ!&q4$Cf!'d0+7g!+:E55jQ!+:E-H!u^$!+9P&!+:50CmQ!+9I$SHT!'lu0rQH!+76$!tW%UdQHUQ!+7107gQHSQHT!sY&H!+71%!+54$!+4Z5Q!+4U%:O1SHVQ!++j'!+4U-Q!'|N&!s9,!+4_&!+4W'!+4O'!+4G'!+4?'!+47':t!sx,7R!ss+85!s=-T!tE/7U!s40V!s40W!sg,!+/Q'!+1X&!+1P4:s!sa-]!so0^!s4+!+15'7QQ7`!sK0a!s4,l!sT'!+09-dO1Q!+0%]HWQDDQCiQ!'wZ4H7Q!'wZF!'vj/SHX!s/%Q7HQ!'vO1H7O4QDLO3QHXQDNO9SHYQHA!{Z&5FQ!'tf3H!#Tw&Z!{S%DQQ!'ta'!{S%!z1%!zj/DT!zj$SH[!#fW'8QHZ!'tV$Q!'pl5HQQ!'m_0!t$/H[!'m_6QD_QD]QD`QHYO1SH\!'^v,!-CW$Dcf0QDdQDeQH!${#$7pO3SH]Q!'ll3Q!'lg0HY!'O>2!'lM6QDk!tJ&!,7{$!'lC+QDn!s@&_!'l>IDpQ!u80H]Q!'i8B!ts5!'hv7!tk-!'hv%!tc:!#m:DDs!#m:$!'f<BDu!uC5!'c6A!uC5!'c67!uC-!'c6%!uC4!tR'wQH\!'`G,H]Q!'`&B!tR5!'_h7!tR-!'_h%!tR2!vgF!#zp%!']-<D|QH\!'Z?,H]Q!'Yz?D~!u56!'W37!u5-!'W3%!u54!t@'!'Vn?E1!t@5!'Se8!t@,!'Se&!t@0!vMEE!#zc%!'Q'<H]Q!'Pf?E6!t{6!'Mw7!t{-!'Mw%!t{2!'Mw/E7!s~6!'Jn7!s~-7!sb%!s~-!uyF!#zy%!'H4DE;!ta6!'EE4E<!ta/!$e~%!ta0!sf/!'B<2:O1SH`QE!'MY$O4SHa!'=IJEYQHV!tG+!':Z&D!tG:!'5Z-H`QE[!sL&!xZ%!'8o$Ha!'55/;QH`Q!'55%:!'552;!'55'H`!'55=:!'55,:!'55$HbQH`!'55'H!s+$!ty0!'2,,f0QEo!tx+0!'2{%;!'2{3!':B/3;QE^!u{'!'1%CE!#72%25Q!'+h-!'0>C!''@03MQ!''+03PQF1O3QF!'/dOHcf@!'/d;!'&L0;!'/JZK!'2u-!'%j$!'%R$!'%:$!'$z$!'$S$!'$4$FAQ!'#[$!'#K$FD!'+_KoQ!'+_2!'7Q/;!xK,!u:LQEop+03JO9SHdQ!'+_-o!'+_-HeQ!$_k-@!'+_$Hf!'+_/Hg!sK3AO2SHh!'+_$Hi!sD3CO2SHj!'+_$Hk!sD3GO2SHl!'+_$Hm!sD3JO2SHnQ!'+_'JO1O1SHoO3SHp!sS3!'+_+L!'+_&Hq!sK3O!sK/!'+_$HrQ!'+_-JO1O2SHsQ!'+_1A!'1x/AO!:tU'QEc!'&i,!xR,SHtO2SHuO2SHvO2SHwO2SHxO2SHyO2SHzO2SH{O2SH|O2!'&c$HdQH|!&vq~!&vq,n!uc$!&x4~!&x43m!tA%!&x4~!&x44K!tC&!&x4&I!#8B$!&jq&HQ!&^$&HQFg!%Ap$HeQH{Q!%Ap+o!%Ap8o!%Ap-H}Q4v!$b7$E!:@Z%!%?a2m!s=+!%?a&Q!%?\$K!s?+!%?\$ap+01`!$VU'!s5&!%?\,!s8'f!$YO+}!%=|&!tK&!%;w2m!s=+!%;w$!t2:f!$V;-!#3,-!%9O$Hee!t<$gQHz!$h#/L!$}<-FQHff8!%928G!%7&,!%4}$SH~!#5Y%6!t&$iQHy!t&3!$}e+EQHhf8!%4F2!si2kQHx!si3!$in+@QHjf8!%4,2!si2mQHw!$j/%Hl!#>{%!$~`$L!$~`~!$~`ZJO!$~`NJ!$~`'J!$~`'J!$~`-J!$~`-I0QGBQHWQ3G!v?$1Q1jf<!$l~,Hm!$l~2F;!$nH0HpQHv!vm'n!vm&!s~,!%3N&Hof<!%3N-Ho!wV$Hp!t-&F>Q!$oj,E~!$oj+FQF=!tA2qQHuf8!%3C2!xU'!sI$rQHtf8!%3C2!sI+H!7\&7!#i',!#iI4!#i=h!46:+!#i@6!-Mr<!5^z21Q5SO!-NO%!s9%!s21!#zVC!69V`9`!$6B/!sr,e!/8vQ26Q1ff0O!-xl&fO2f3!#yY9;f0!#=Q2W!#=Q/W!#=Q-!'Bl,b!'Yu:!#=t1!}$&aO1fFp+021!7|d/!#xI~!#xI?!7,G$!#rx6O!$dv+HcO2!$bM$!$do-!$da%!s+$!$dYC!sL$q!sLH!$dLc!tl$!$d>%!s+$u!s+$!-9u$w!s+$!%@;$y!s+$zp!$c`~!$c`~!$c`~!$c`~!$c`~!$c`~!$c`~!$c`{!sL$|f0O1n200213k!sM%2!sV$!s'$i3}2b!sU%!~9%ki3~!9r$$B213~i403AMSpB2140i412H1!s2$1i422H!s_$42i434S176!s4$3i444S168!s4$4i454C18!sP%5i465Vwr!9^~$46i473Vti!s3$7i486Vinlen!s6$8i493Va!sC%9i4:3Vn!s3%:i4;3Vh!~,$4;i4<3Vih!s3$<i4=3V!$rP$4=i4>3Vsl!s3$>i4?5Vlo!$ow$4?i4@4V!$o\%4@i4A7Vhshift!s7$Ai4B6Vhmas!sU%Bi4C3Vh!sq%Ci4D3Vh!sa%Di4E6Vw!sP+Ei4F3Vp!sP%Fi4G4Vwsz!s4$Gi4H3Vw!sA%Hi4I3Vw!sk%Ii4J2FA!s2$J!w{$mpB0140!yC?213Fi4K3AMB!s_$K!s_%i4L3SSZ!sf$L!z'BFi4M3SSH!sS$M!sSEN3SSP!sS$N!sSEO3SSW!sS$O!sSEP3SSS!sS$P!sSEQ2TB!sR$Q!sRER3RT!}V$4R!sS=i4S2SH!vd$Si4T2MF!s2$Ti4U2!{b&Ui4V3MS!{,%Vi4W3_H!t3$4Wi4X3Hgr!s3$X!}I+0!t`9!s+$m!u-EY2Hz!sx$Y!~CCi4Z4U!}f&4Zi4[4UPV2!s4$[i4\4UHD!s4%\i4]4UST!}O%]i4^4UST!~,%^i4_3US!s3%_i4`3US!sN%!8~VLfJQ33f!'wR$!#nG,!:Wc1HO1O2SI1!:WfkHO9SI2Q2!'kIP!tV$1SI3!'kF3fJ!'kC8fJ!'k@2!uB%!#bW'SI!#r1%!s$1pB0!#iu/e!voO!#f^%2!#f^,2O2dO3Q1=e!w2;I1QE_Q1=eQHbQ1=e!$0C0!w'0!vW/!#^4'1Q1MO2!70I:f1Q!<#5$X!s>5wO!;Vg$!s>3HQ15Q3F!;x7+3F!;y4'j!sU;I!sU-I!sU'!ww1!;VO2!;y=&f!#iz$I5O2!x$%I5!x@1!t6/N!t6-N!s_&6!s_+6!s_$!xIJi4a4Lil!#3+$ai4b4Lai!s4%bi4c4Ln!s4&ci4d3L!#9:%di4e3L!#8Z%ei4f3LIN!s3$fi4g5Lstrm!s5$gi4h3LHD!s3$hi4i3LPV!s3$ii4j2LW!s2$ji4k2L!#4e$ki4l3Ls!#<]$li4m3O18pB014mi4n2O!s2%ni4o3O19!s3$oi4p3O26!s3$pi4q3O25!s3$qi4r3O2!ue$4ri4s!uy&4si4t2H!#8;$ti4u2HK!s2$ui4v3HRI!s3$!#Fl$H!vJ$Ti4w4regs!s@$wo").
Qed.

Lemma ol_loopA : forall f regs m s,
  SRI m s -> SC s -> OI s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp regs -> KREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) ->
  sslots m TSL -> sslots m LSL -> 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) < Z.of_nat f ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) /\ SC (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) /\ OI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s) < 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.setdict_outer f s))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp R /\ KREGS R /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using AMEMCPY AMEMSET H160 H168 H176 HAM HD2 HF HFR HFRap HFRb HFRimg HFW HINP HLFimg HROM HSHW HUB HUBT PV2 RBUF ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HSR HKR H15 HTS HLS H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  destruct (oh_entryA regs m s HRI HK HOI HSR HKR H15 HLS H3) as (R1 & Hms1 & HSR1 & HIR1 & HIV1 & Hfr1).
  assert (HKR1 : KREGS R1) by (eapply SetDict6aC.KREGS_via; [exact HKR | exact Hfr1 | reflexivity]).
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loopA (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HSR1 HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HSR2 & HIR2 & HIV2 & Hfr2 & Hag2).
  assert (HKR2 : KREGS R2) by (eapply SetDict6aC.KREGS_via; [exact HKR1 | exact Hfr2 | reflexivity]).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  pose proof HIR2 as (B15 & B13 & B12 & B14 & B16 & B17).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct (oh_exitA R2 m2 s1 (str + n) HRI2 HK2 HSR2 HKR2 B13 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & A18 & Hfr3 & Hag3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6aA.SC, FillWin6aA.CSTL in HK2 |- *; dsred; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI s2) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI; subst s2; dsred; lia).
  assert (Q2 : getr R3 2 = zw sp) by (rewrite (Hfr3 2%bv eq_refl); exact (proj1 HSR2)).
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrAU.f_deflateSetDictionary + 0x6f8)) : word) HRI3 HK3 HW3
              ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB3
              ltac:(apply ret_ok_even; reflexivity) A1 Q2 A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4 & HB4 & HagF).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (HSR4 : SREGS S sp R4).
  { eapply SREGS_via; [| exact Hfr4 | reflexivity]. eapply SREGS_via; [exact HSR2 | exact Hfr3 | reflexivity]. }
  pose proof HKR2 as (K1 & K9 & K18 & K30).
  assert (Q9 : getr R4 9 = zw ((S + 172) / 2 ^ 3 + 2147450880))
    by (rewrite (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl); exact K9).
  assert (Q18 : getr R4 18 = zw ((S + 180) / 2 ^ 3 + 2147450880))
    by (rewrite (Hfr4 18%bv eq_refl); exact A18).
  assert (D2 : disj_franges [(S + 128, 4); (PV, 2 * ws); (HD, 2 * hs)] sp 184)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (D3 : disj_franges [(S + 172, 4); (S + 180, 4)] sp 184)
    by (intros x Hx HL; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn in HL |- *; lia).
  assert (HTS4 : sslots m4 TSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HTS | reflexivity | exact Hag2 | exact D2]. }
  assert (HLS4 : sslots m4 LSL).
  { eapply sslots_agree; [| reflexivity | exact HagF | exact LFW_frame].
    eapply sslots_agree; [| reflexivity | exact Hag3 | exact D3].
    eapply sslots_agree; [exact HLS | reflexivity | exact Hag2 | exact D2]. }
  destruct (oh_checkA R4 m4 s3 HRI4 HK4 HW4 HSR4 Q9 Q18 HLS4) as (R5 & Hms5 & A15 & A105 & HKR5 & Hfr5).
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
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI. split; [exact HW4|]. split; [exact C3|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word) m s6a_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word)
                            else ((waddr! (AddrAU.f_deflateSetDictionary + 0x788)) : word)) m4 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
  assert (HSR5 : SREGS S sp R5) by (eapply SREGS_via; [exact HSR4 | exact Hfr5 | reflexivity]).
  assert (G35 : getr R5 3 = getr regs 3)
    by (rewrite (Hfr5 3%bv eq_refl), (Hfr4 3%bv eq_refl), (Hfr3 3%bv eq_refl), (Hfr2 3%bv eq_refl);
        exact (Hfr1 3%bv eq_refl)).
  assert (G45 : getr R5 4 = getr regs 4)
    by (rewrite (Hfr5 4%bv eq_refl), (Hfr4 4%bv eq_refl), (Hfr3 4%bv eq_refl), (Hfr2 4%bv eq_refl);
        exact (Hfr1 4%bv eq_refl)).
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  -
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f) by (rewrite Nat2Z.inj_succ in Hf; lia).
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HSR5 HKR5 A15 HTS4 HLS4 L3 Hf3)
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & A106 & HSR6 & HKR6 & HTS6 & G36 & G46).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    split; [exact A106|]. split; [exact HSR6|]. split; [exact HKR6|]. split; [exact HTS6|].
    split; [rewrite G36; exact G35 | rewrite G46; exact G45].
  -
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A15|]. split; [exact A105|]. split; [exact HSR5|]. split; [exact HKR5|].
    split; [exact HTS4|].
    split; [exact G35 | exact G45].
Qed.

Local Abbreviation Y0 := (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)).

Theorem sd_loopsA : forall regs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x438)) : word) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 180) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start ds + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) <= 2 ^ 62 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water ds <= 2 * ws ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
                          then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x780)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' Y0 /\ SC Y0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs Y0 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water Y0 <= 2 * ws /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Y0 < 3
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead Y0)
    /\ (3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S)
    /\ sslots m' TSL
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4.
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176 HFRm.
  intros regs O1 O2 O10 O22 O25 O26 O19 O8 O18 L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6aA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6aA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  destruct (sd_fw regs mem ds ((waddr! (AddrAU.f_deflateSetDictionary + 0x438)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) O1 O2 O10)
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1 & HagF1).
  set (s1 := fill_window ds) in *.
  destruct (first_checkA R1 m1 s1 HRI1 HK1 HW1 A2
              ltac:(rewrite (Hfr1 22%bv eq_refl); exact O22) ltac:(rewrite (Hfr1 25%bv eq_refl); exact O25)
              ltac:(rewrite (Hfr1 26%bv eq_refl); exact O26) ltac:(rewrite (Hfr1 19%bv eq_refl); exact O19)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 18%bv eq_refl); exact O18))
    as (R2 & m2 & Hms2 & HRI2 & HTS2 & B2 & B22 & B18 & B30 & B15 & G32 & G42 & HLP).
  rewrite (Hfr1 3%bv eq_refl) in G32. rewrite (Hfr1 4%bv eq_refl) in G42.
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f_fill_window) : word) mem s6a_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrAU.f_deflateSetDictionary + 0x500)) : word)
                            else ((waddr! (AddrAU.f_deflateSetDictionary + 0x780)) : word)) m2 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1 | exact Hms2]. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (HLP L3) as (HSR2 & HKR2 & HLS2).
    assert (HOI1 : OI s1).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loopA (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m2 s1 HRI2 HK1 HOI1 HSR2 HKR2 B15 HTS2 HLS2 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & A103 & HSR3 & HKR3 & HTS3 & G33 & G43).
    pose proof HSR3 as (Q2 & Q22 & _). pose proof HKR3 as (K1 & K9 & K18 & K30).
    exists R3, m3. split; [eapply mstepsF_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|].
    split; [exact Q2|]. split; [exact Q22|]. split; [exact K18|]. split; [exact K30|]. split; [exact A3|].
    split; [intros _; split; [exact A103 | exact K1]|]. split; [exact HTS3|].
    split; [rewrite G33; exact G32 | rewrite G43; exact G42].
  - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m2. split; [exact Hms|]. split; [exact HRI2|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|]. split; [lia|]. split; [exact B2|]. split; [exact B22|]. split; [exact B18|].
    split; [exact B30|]. split; [exact B15|]. split; [intros; lia|]. split; [exact HTS2|].
    split; [exact G32 | exact G42].
Qed.

End SDD.
End FXG.
