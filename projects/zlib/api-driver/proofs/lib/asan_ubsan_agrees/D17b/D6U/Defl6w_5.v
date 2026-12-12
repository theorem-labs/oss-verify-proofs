(*         (Part D, unit E, E14 gzip wrapper,           ): deflate()'s gzip trailer (wrap 2), on the set-16 UBSan image:
   - [t30_blk2]: the FINISH test at +0x1018 with flush = 4 and wrap = 2 goes past `bne wrap, 2` (+0x1034) to the eight
     inline put_byte of the crc32 (strm->adler) and total_in, little-endian (deflate.c's GZIP trailer), then to +0x1218
     (flush_pending(strm)). Its state is the model's RefDeflateTrl1.tb_post.
   - [t38_blk2]: +0x1220 with wrap 2: wrap := -2 (Defl6_6_free.t2_st), then the return value, to +0xf58, as Defl6u_4.t38_blk does for
     wrap 1 / -1. +0x1218 itself is Defl6u_4.t30b_blk (any wrap).
   - [t30_blkn]: the FINISH test at wrap 2 / -2 when no trailer is written (flush <> 4, or wrap -2 after the trailer):
     to Defl6u_4.t30_pc, as Defl6u_4.t30_blk does at wrap 1 / -1. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6w_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3 Defl6u_4.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6w_5 () := KReplay.lz_vm "#%%MC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR!s|g8!s|%_15HREGS!xA25Logic2eq00C8!x9[PropExec4getrK!ymD!{&>1Z!z{/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strmI!ui?!{F]!|T@7ds_wrap!xa83and00C56Stdlib6ZArith6BinInt1Z2le!wl@1!u%y8cs_adler!v0}strm!um>t!sB<3pow!tey;cs_total_in!t0y:ds_pending!uV=add!sC=mul!tiy>ds_lit_bufsize!}'_7BitsLib2BR!#66d6Segs6u8s6u_segs!#9zoFd!supRZ!wby9ds_wind!{_{7ds_prev!t+}head!v:~_!zq$!t-x<ds_hash!t1$!#=L9x00I!#=LZ6CatSim6msteps!#>=gmkst!}/l7s6u_rom!v|l>Ref!w#&Trl17tb_post!#Fb;4bool00!#4?^9!#?6$Tac6reg_inK!t;<list!#A23!sF31K!t{A2!#6<f6BR_out!#A4g;dsl_scalars!swh:dsl_arrays!y/l9TreeM!s0$tree_len!t{i9dsl_pendA!su_6MemRel9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#@7&_bufC!#F97notK!#QPB2!vDf5cell!xyi8p!#<7%!u/<3na!~_?!sE$!#HDl6ZIface7arr_len!s~xget!#MYjprev!srkhea!{_aZ!#53&z!#53i!sw'9zsl_inpu!#<4e<DeflBlkApi6u:zsl_outA!#WMkKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!#M@<sub!|]s3ar!#Rpy8cs!z0&!uF;6of_natC!#6o;length!tmy:cs_out_!#JB{<cs_avai!|,$!#9d76eq_in!#Nno<region_fact!#3@h6zp!#C:c!sr'5zp!#W-^!uf69dsh_flush!s|o8!#@R$_iC4!zy&9micromega;ZifyClasses;rew_iff!y[$!xP2Peano2lt!siB5mkrelI!#=2?!#_234Znat5Nat2Z6inj_lt!#c`72eq01I!tN5:ZM!tY,!sw$!vN$!#k[=!#JB$0K!sr56VarMap1t!t88!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#O]A1!sxA=!sx0C!xo<4find!#86;3fs!#5w,5Lists7ListDef3nth!x;=prod!#SN]3D6S@!#=g,_free3ZRFK!t@A1!uA=snd!#m`@;bv_unsigne!#8Hj6uApi5dpu_S!sxo8dpu!#iJ$!s{n6dpu!#8Rl!sy,za!#GNip_zalloc!tpuf!tph8zp_zfree!toe!#wf'9frame_img!#aD8or!#{of!#Ga/6zrh_S8!#DJ<modulo!tDr9zrh!{9$8!t#r7zrh_PB1!s}r5zrh_O!#56dSlow6_1_free6wf_lb!#n3e4DS6u9ds6u_wrap!#Xde4cell!tgj<!tg$!#tH&!szi@!sz/_buf!#TJl!#z9$!sug<zsl!#xBd!#G<6apart_ij!tu_:FillWinMem5!sv$!#=Sp:zr_!#Lq$sK!#?896Forall02I!zo_!#kE$8sidecond!#l;`!st+c_deno!#N'_!#m/+3mkE!#@7<app!t5i6NoVa!#cR`!ss,2F!#o|i3F0'K!xOo1K!$<<?5Instr;branch_!sX&!|6_!$2N+4expr02!stp1!v:p5!v:T4!sXT2!sXT5!vPp3!stp8!stp=!x<p3!stf6!#7'$01C!u^i2!#sX`!#?F%<cell_read_a!#_y88!#_y$_r!#TaH1!#F>;9mod_small!#[GA9and_morph!sOB6eq_if!#tf88!#\s$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#]qDapp!v@<>pow_pos_nonne!#K@8!$B:$!$>J<:pow!sf&!#\NE5!xCI3!#ZpD7!$-Qd3rdn!#yaC1!$O%:?!s<26BvBase=bytes_le_to_Z!#Y-;:comparison00K!sLG2!#ba=9i!x2'!y#69SatDivModCZ_mod!sP&!w{=!#ai+2!wNE2!xdF8K!#]Y?!#d0/2!y8D5Psatz06!sOK2!tLN1!v,@3!ubF6!vQE!{DF5!t8F3!}J<4lxor!#tr<ltb!t,F7!~m85False00!#5Z75proj2!#VO<ltb_ge!sFA!$H2=7add_0_r!#JuB1!#J#e9scs!#J$n=!tj%_of_rev!#mB73and!u2a!t=,7pins_okI!#@rn0!zvE4!}KK5!sOK7!#@Mjvv!vyi8vb_go!#N,k8f!sup7rg!su$I!#Dol!#S^f7flat_ok!sqf6sok_ok!#=,J>Riscv!sE+8store!tXb!w5,>symex_!s{'!#612!#yx%e!#y6Ee!#CQA7!#{/%!#6<<to_na!#4]i8!y]&!zTj;!vE&ou!$&Jf!#jS'4dfCu!#MAe9sym!$gt%!#V0p:!}=gsentry00K!srm1I!vSp!#3$f3run!z'j!uZ$!ti%!$e0=N00!#xu@5bv_eq!#5Sfregs!#5Sj_reg!#8zjchang!#U,`!st-sr_pi!$M3`!u\&5sr_id!vMginv!w?i4s_pc!snf9mem!#E-d!vF+_log!#Rg[7CatExec6wbytes!#RGRZ_to_le_!sc%!#K4;di!#Fm82ex01!#8[jw_4;DI_put!t]$!s}\!$AE@!t,+!#=A4!#Sk/div!#Sk0!t^l>!t^'etters@!#u_&!uod!$#x5HREGS_via!~~i:!$]{$_sub".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_pc := (Defl6u_4.t30_pc flush).
Local Abbreviation t30_blk := (Defl6u_4.t30_blk ROM mem S p zp ds flush ra sp HF).

(* the walk kit, as in Defl6u_2 / Defl6u_4 *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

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
  | |- _ => side_closer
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
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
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
(*     (             ): ob_sc / ob_sok cut at their first step, so each resulting goal gets its own sentence *)
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_a := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_b :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.

Local Abbreviation DI_put_byte := (Defl6w_4.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap' := (Defl6u_4.DI_st_wrap' ROM mem S p zp ds flush ra sp HF).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

(* ===== +0x1018, flush 4, wrap 2: the eight trailer bytes, then +0x1218 ===== *)

Local Ltac tbsc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte; lia
        | vm_compute; reflexivity ].

Lemma t30_blk2 : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush -> flush = 4 -> ds_wrap X = 2 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 32 -> 0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  0 <= ds_pending X -> ds_pending X + 8 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x11ec)) : word) M s6u_rom)
    /\ DI m1 M (tb_post X)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6w_5 ()) [] "#9p{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef2f1f0O<g009NS1F!s],5flush!s[$f4O5g00:_S1G!tk%;9S1Hf5g00<@S1IQ!uu$<cS1J!uc$!v0$KO1S1Lg00=AS1Mg00=]S1NQ15Q1LO2dO3O2g00>@S1Og00?JS1Pp,1p!u`%QO3Q!t;$Q1Hf6Q!t1$Q1JQ11!t+&RO1S1SQ1MQ!sz&S!sz&Q1O!u3'O1!sl$g00@VS1T!s='!sn$!wO$U!t4&Tg00A4S1Vf5O1Q!u;&!wx&WO3g00BRS1Xg00BmS1Yg00CIS1Zg00CgS1[g00EFS1\f6!sY%]!uP$FdS1^Q1]g00G@S1_Q1W!t%$!xb$`O2S1aO2O2Q1XQ1YQ!st$G]S1bQ1\f7!so%cO2Q1^Q1cQ!se,!yD$dO2S1e!se%!sb&I?S1ff8O1!s:$g00J`S1gQ1ff9!uJ&!z5$h!tj$K=S1ig00KZS1j!y4$O1Q1UO2S1kO2f9Q!ycHQ1DQ1Ef<f;f:O<Q!v?$M?S1lg00NFS1m!vi'!s%+1!|%71!s/11!wA+nO1S1oO1S1pO1S1qO1!s$'S1rO1S1s!s8,!s<%t!t@71Q!sO5u!ti:1Q1r!sR1O1S1vg00OX!u|=O6S1w!vI1Q1kf<f;O;!v5%PgS1x!vqM=f<g00R6S1yf;O1g00SVS1z!s2&U4S1{f;O1Q1\f;O1O?!y[$!{/&VRS1|!sD%|!xI&O3!sG/X2S1}!sG%}!sG-GQ1TQ1j!s?%!y''O3O2O2!yJ$YUS1~Q1>!s%$~Q1B!s%$Xg00YoS20Q1mg00[8S21p,2fxfA!}l$<!w/4!w[+1!s2=!xo%22O1S23!wV3!wb024Q1MO3S25f?g00\?S26O5Q!tS'1!tSI!s;-23O1S27!tA?8!tA&9f0Q26O5S2:!w$&!|DN@f0g00]PS2;f>O1!|N$Q!#7#:1O5S2<Q16Q15O1S2=!#5,$_0S2>g00_PS2?!sv$`]S2@Q2=!#60&L!ty&AQ!s=0S!s=&B!s=1!vC%nO1S2CO1!sJ$!sG4o!s?;2Q!wv%D!sG&g00a=S2EQ2=!y^$!s$&S2F!ye$a]S2GO3S2H!#87+3f1O2S2IQ1HfC!s2%JO3!#;6$i201rpB1120!zQ%i211MpB0121O2i221R!s3$2O2f0Q1lQ1mQ1tQ1uQ1vQ!}T7>f=!}T$Q!}OO@f?Q1yf>O1Q1z!s,%{!s,%\!x4$!}@,Q1|!s?%!};6Q1}!sB%!}67>!}67!tvSAf@Q1yf?!tv%!s,${!s,%\f?!tv4?!tv>?!tv;?!tv5Q!#3#6Q!~z$!}H+EQ25fC!|F$Q!|FWDf0Q2;fB!|A'2<Q2=Q!y\+!yS%Gf1O2!yP'!yK/!yF'!yA/!vuNCfBQ1yfA!vu%!s,${!s,%\fA!vu4B!vu>B!vu;B!vu7!s{-C!s{>C!s{;C!s{3!wpGIQ25fG!wp]H!wp%F!wp@K!wpO!uz'E!uz>F!uz;F!uz5!s]-G!s];G!s]1!vWGMQ25fK!vW]L!vW%J!vW@O!vWU}fI!u\;J!u\1g00b=!#6@CLfKf=!#D#&cHS2K!sY/fL!sR'fKO8!sK%dYS2LQ1m!sB%fKO4!s>%eiS2MfKO1!s5%gFS2N!sM'p!sM,hUS2O!tY+fL!vy$g00ibS2P!sz%g00jlS2Q!w<%2PfLg00l:S2Rp,1pO1Q1kO3!#L3$mMS2S!uy$A!sw&0O1g00mfS2TQ1@O1S2UO3O1S2VQ!sP'fNf1O1Q!s?%!#:8&31x!wH$!#7S%!s$'!tP$!v21M!v2+L!v2$Q!v,%!s=$fL!u^$Q2MfL!v$$Q!u{%M!sV&!sC%!uv-M!u[+!sf$Q!ul-MQ!ug3Q!u;/O!u;4!u65!{PGRQ25fP!{P]Q!{P%O!{P@T!{PN!w52O!w5+N!w5/P!w5$O!w5+O!w5/P!sV$O!w55P!v|+P!w53P!w5AR!w5H!tl'Q!tl$P!tl+P!tl/Q!tl$P!tl5!t[,Q!tl3Q!tlAS!tlD!xyGVQ25fT!xy]U!xy%S!xy@X!xyO!vk$S!vk$R!vk+S!vk/T!vk$S!vk5T!vZ+T!vk3T!vkAV!vkF!tW$T!tW/U!tW$T!tW5U!tF+U!tW3U!tWAW!tWB!xBGZQ25fX!xB]Y!xB%W!xB@\!xBOMfV!vV/X!vV$W!vV5X!vE+X!vV3X!vVAZ!vVD!tK'Y!tK$X!tK5Y!t:+Y!tK3Y!tKA[!tK@!wyG^Q25f\!wy]]!wy%[!wy@`!wyO!vJ$[!vJ$Z!vJ5\!v9+\!vJ3\!vJA^!vJB!t61]!s}+]!t63]!t6A_!t6>!wXGbQ25f`!wX]a!wX%_!wX@d!wXO!v5-_!u|+`!v53`!v5Ab!v5@!sh$a!sy3a!syAc!sy<!w-GfQ25fd!w-]e!w-%c!w-@h!w-OPfc!ux3d!uxAf!ux>!sf$e!sfAg!sf:!v^GjQ25fh!v^]i!v^%g!v^@l!v^Qg!ueAj!ue:fV!#U+OjfiQ1yfhO1Q1z!s,%{!s,%\fh!#U+%g00nHS2WQ1mfjg00oQS2X!ti'JQ13O1g010_S2Yg011>S2Z!s8$1]S2[Q1TQ1yfiO1O2g0135S2\!s:/O7!vO$!t''14MS2]!t''WQ2Y!s%$Z!#b\$^Q!sw&z!sc%Q!sr&z!sr95YS2_!sr-!se+{!se1{!se-g016eS2`!sj$Q!#qN&!v[&1SQ1\!sS$6!sQ%86S2a!sQ$!sH$!sD'!#Nr$19ES2b!sA23!sA%:_S2c!wmMkfj!sg'<g01<2S2d!sK$!vf&!uy&!uA&!sQ'5O!#BX'!#3NHoQ25fm!{n]n!{n%l!{n@q!{nO!x:$lQ!z-3!y''!x?'yfk!x?/!s5&!x~/mQ!ym0!y`-l!y`1l!s`6!y[:!s`0{!s`0!yV$m!yV9l!yV&Q!yQ%m!y6+l!yQ&Q2b!s<2!#6B$!yGNnfm!sb'<Q!yB-l!yB%!s,$!u$$!sL'!yB2!us'n!vU<m!vU1m!vU3n!vU<!s`0{!s`0!vU$n!vU9m!vU1n!v?+m!vU-!s<1!vUTofn!sb'!vU0m!vU%!s,$!u$$!sL'5!|oQsQ25fq!|o]r!|o%p!|o@u!|oTp!xT<o!xT1o!xT3q!xT<p!xT1p!xT3q!xT9p!xT1q!x>+p!xT-!s<1!xTTrfq!sb'!xT0!u<$z!s,%!u$$!sL'5!|%7r!uq<q!uq1q!uq3r!uq9q!uq1r!u[+q!uq-!s<1!uqTsfr!sb'!uq0q!uq%!s,$!u$$!sL'5!{EOwQ25fu!{E]v!{E%t!{E@y!{ETt!wp<s!wp1s!wp3u!wp9t!wp1u!wZ+t!wp-!s<1!wpTvfu!sb'!wp0t!wp%!s,${!s,%!sL%5!za0!u5$v!u59u!u51v!tw+u!u5-!s<1!u5Twfv!sb'!u50u!u5%!s,${!s,%!sL%5!y}M{Q25fy!y}]z!y}%x!y}@}!y}O!w4$x!w49w!w41y!vv+x!w4-!s<1!w4Tzfy!sb'!w40x!w4%!s,${!s,%!sL%5!yA-!te$z!tO+y!te-!s<1!teT{fz!sb'!te0y!te%!s,${!s,%!sL%5!xqJp+01@Q25f}!xt]~!xt%|!xt?p+01B!xwO!vj$|!vT+{!vj-}!s<+|!vjW~f}!sb'!vj0|!vj%!s,${!s,%!sL%5!xO+bf~!tJ+}!tJV!w4$f~!se'!tM0}!tM%!s,${!s,%!sL%5!x7LDQ25!w/$!x:\p+01C!x=$p+01A!x@CF!x@Ob!sy$!v^'!v%$!vaZC!u[%!sk%A!vg2!s:&Q1z!s0+{!s0+!sX+5!x@&!tGQD!tL$!sm&B!tG6B!tG+B!tG+B!tG+BO1O5!x:JH!x:&F!x:`G!x:+E!x:CJ!x:O!vUQF!tO$!u{&D!tW&g01=BS2e!sG$O1Q1X!sz&!s6+Q2Og01>WS2f!t1@!t#&EO1O8!uk$!si%!yp%P!s3$g01?gS2g!s\'O2S2hQ1DO!#[U2!wA$!#g;@!x`1F!x`+F!x`+F!x`+F!x`NL!x`&J!x``K!x`+I!x`CN!x`K!sH%f0Q!wt%H!wt2I!wt'Q!woIH!wo'J!sd%!wo-IQ!w]=K!#krB!t`,J!t`RI!t`'K!sd%!t`-J!t`>L!#i5>!y=1J!y=+J!y=+J!y=+J!y=NP!y=&N!y=`O!y=+M!y=CR!y=S!wN,L!wNRL!wN'N!th%!wN-M!wN>O!#m]B!tNKM!tN'O!tS$!tN/N!tN>P!#k8<!xt1N!xt+N!xt+N!xt+N!xtNT!xt&R!xt`S!xt+Q!xtCV!#33T!w<KO!w<'Q!vk$!w</Q!w<>S!#oNA!v=&!sf<T!#oN:!wz1R!wz+R!wz+R!wz+R!wzNX!wz&V!wz`W!wz+U!wzCZ!wzU!vT$T!vT>W!vTIU!vT+U!vT+U!vT+UO1O5f0!sZ2V!sZ+V!sZ+V!sZ+V!w0%!$Ae&!#h~&!tb$O1O2Q1iQ1W!$Bq,2S2i!w$&!sX/z!sX-!$CE6!#Wy&!sM-}!sM2g01@DS2jg01AXS2k!tp&WO!v9$!s5$!sW&1S2l!t'/1gg01C7S2mg01CWS2nQ1Tg01D7S2o!sm/O2O1S2pg01EXS2q!sA/S2rO2Q1gQ2mQ!sf$Q!sa%!tA'O2S2sO1S2tQ!s_%!s?/u!t\&YQ1ZQ!so%YQ2tQ2p!y0%O!#V:Jp+01]!{7&[!{7`\!{7+Z!{7C_!#EzM!y=5Y!#]:$!y'<Z!y'IZ!y'9Q2jQ!xy+Z!xy%!xj2!wx3!sO'!x[%vQ!xV+!#wL%wO2Q!wx2w!wx,v!wx1!uH7[!uHI[!uHF[!uHK[!uH,x!uH,!s<$S2y!uH5y!uH,x!z@Ta!z@&_!z@``!z@+^!z@Cc!z@[!wV$]!wVI^!wVF^!wVK^!wV,z!wV,!s<$S2{!wV5{!wV,z!yv>!tw$_!twF_!twK_!tw,|!tw,!s<$S2}!tw5}!tw,|!yMRe!yM&c!yM`d!yM+b!yMCg!yM[!w,$a!w,Fb!w,Kb!w,,~!w,,!s<$S30!w,4!s9$!w,&~!x|2!tN/c!tNKc!tN+31!tN,!s<$S32!tN52!tN+31!xSPi!xS&g!xS`h!xS+f!xSCk!xSQ!v\/e!v\Kf!v\,3!v\,!s<$S34!v\54!v\,3!~$3!t/8g!t/,5!t/,!s<$S36!t/56!t/,!#hBNm!wc&k!wc`l!wc+j!wcCo!}8T!v=8i!v='!v:,!s9&!#4M2!sE'j!sE&!|R&!sx4!sF&!s&$2!sf6k!sfBk!sf,!wBI21!wB&o!wB_20!wB+n!wBB23!wBO!ut1m!utBn!ut,g01G;S37!#6<,y!u]$!sg%T!#zb$!uw&!$4u9f0!$4h'!uZ$!t&$7i241z!tr$4frQ2ifEO6!st,0!$5k=i!su/1!$'{&!tr0z!t7+!tr02!$+x1!th,!sW$!ul%7!tc&o!#?:+fB!tj/1!$,f2!sN+!st00!tg7{!t6+!tg03!#~B1!tg,!sW$2!tg0l!#:T+f?!tg/2!$#02!sN+!st0!u]&g01GW!z\C!$zJ'ra!zi/,2HH!z]%!|j&D!sD$!yj$!sN&!%-V'1Q27O1S38O1S39O2S3:O2S3;O2S3!si/Zp,1SO2S3=!s5$gp,1S!%'S<!s+%R!zh$!s$2S3>O2Q!t4%?O2S3@!t4'^!{m$!yo&!{g%1g!z$,2i!s^&O2S3A!ti/!x`+!s[,]!s[7B!s[1_!s[3!we+!#S]$!#?c'2!sj-C!sj1!$GM%O2S3D!sm'!$Ga,!u_'EO2S3F!sa0!%65'2S3G!sa&!s:'!vw02D!vW'HO1S3IO2S3J!s~&KO2S3L!s~/g01I0S3M!y=$!uS-!s8+Q2uO2S3N!uH+O!sb/J<S3P!sb+S3Q!w]$gQ!s;+!|9&2l!v40RO2S3!y5$TO2S3UO2S3VO2S3WO2S3XO2S3Y!#89$3<Q3Y!#7\I9!#7\$27!#7\_8!#7\&26!#7\B;!#7\M!u?&XQ3@Q3X!uHJ=!uH&;!uH`<!uH+:!uHC?!uHO!u?%XQ3AQ3W!uHJA!uH&?!uH`@!uH+>!uHCC!uHO!u?%XQ3BQ3V!uHJE!uH&C!uH`D!uH+B!uHC!%%lN!u?&XQ3CQ3U!uHJI!uH&G!uH`H!uH+F!uHC!%#DN!u?&XQ3FQ3T!uHJM!uH&K!uH`L!uH+J!uHC!$~5N!u?&XQ3LQ3S!uHJQ!uH&O!uH`P!uH+N!uHCS!uHO!u?%XQ3OQ3R!uHJU!uH&S!uH`T!uH+R!uHCW!uHOOQ3Rg01KG!#BBd!#AT$!%L&%2S3ZQ1Y!%K{/4O1S3[O2S3\O2p+02B!$^fNp+02V!vo%!#Hq$T!#mK&!s0%{!s0+\!s0&!%4~$!#EO'V!$WiD!t,$O1!$Ef+!s8,!$N0,!ss&!$Nm8!si4z!si>!$G98!si4{!si3`!si+!$@}6!sT'!$A$+!sR$!sI$!sE-!$;[%!sB8!za$!$1bP2W!t`&!sk+!$5912!#rx'2!#rx'2!#rx'!sX$!$^lRp+02[!|n&Y!|n`Z!|n+X!|nC]!|nN!x[+X!z;IW!z;4W!yP6Y!z;?X!z;4X!si9!z;=X!z;4X!z;6Y!z;<X!z;4Y!yw/X!z;1!sB4!z;WZ!t`&!sk+!z;3X!z;+X!z;+X!z;+XO!$_e:!t'$!w6?Y!w64Y!w66Z!w6?Y!w64Y!w66Z!w6<Y!w64Z!vr/Y!w61!sB4!w6W[!t`&!sk+!w63Y!w6+Y!w6+Y!w6+YO!$`FRp+02_!~I&]!~I`^!~I+\!~ICa!~IW\!yD?[!yD4[!yD6]!yD?\!yD4\!yD6]!yD<\!yD4]!y$/\!yD1!sB4!yDW^!t`&!sk+!yD3\!yD+\!yD+\!yD+\O!$a68!t%$!vI?]!vI4]!vI6^!vI<]!vI4^!v,/]!vI1!sB4!vIW_!t`&!sk+!vI3]!vI+]!vI+]!vI+]O!$afPp+02c!|e&a!|e`b!|e+`!|eCe!|eW`!xW?_!xW4_!xW6a!xW<`!xW4a!x;/`!xW1!sB4!xWW!sp%!sk-!xW3`!xW+`!xW+`!xW+`O!$bM6!t#$!u\<a!u\4b!u@/a!u\1!sB4!u\Wc!t`&!sk+!u\3a!u\+a!u\+a!u\+aO!$btNp+02g!{3&e!{3`f!{3+d!{3Ci!{3O!wj'd!wj<c!wj4e!wN/d!wj1!sB4!wjWf!vN%!sk,!wj3d!wj+d!wj+d!wj+dO!$cR4!s}%!tj-e!u-1!sB4!u-Wg!sp$!sk-!u-3e!u-+e!u-+e!u-+eO!$csO2k!yp&i!yp`j!yp+h!ypCm!ypO!w<'h!vx/g!w<1i!sB/h!w<Zj!uz%!sk,!w<3h!w<+h!w<+h!w<+hO!$dE/!sx%!te-i!teZk!sp$!sk-!te3i!te+i!te+i!te+!%0z%!xyJo!xy&m!xy`n!xy+l!xyB31!xyO!vs$l!vs/k!vsZn!u[%!sk%l!vs6l!vs+l!vs+l!vs+!%-S%!tGVo!tL$!sm&m!tG6m!tG+m!tG+m!tG+m!$MrL33!x:%31!x:_32!x:'30!x:C5!x:O!vUP31!tO$!u{&o!tW+e!sB$O!$_b/!s6&!$SrK!uN$8!ua$!sd%!yf%P!vY&!$O\:33!$dAM!tb%z!s0+{!s0+\!s0&!xDL7!xD&5!xD`6!xD+4!xDC9!xDK!sH%f!$dA%33!w]24!w]R3!w]'!ue$4!w]/4!w]>6!$dAK35!t`R4!t`'6!sd%!t`-5!t`>7!$dAK!t`%z!s0+{!s0+\!s0&!y=L;!y=&9!y=`:!y=+8!y=C=!y=S!wN,7!wNR7!wN'9!th%!wN-8!wN>:!$dAi!v&$!tN$:!tS$!tN/9!tN>;!$dAI39!xt+9!xt+9!xt+9!xtN?!xt&=!xt`>!xt+<!xtCA!#33T!w<K:!w<'<!vk$!w</<!w<>>!$dAD3=!sf>?!$`kG3=!wz+=!wz+=!wz+=!wzNC!wz&A!wz`B!wz+@!wzCE!wzU!vT$?!vT>B!vTI@!vT+@!vT+@!vT+@O1O5g01L]S3]!utC!#wm=!%TW&!s%%^O1S3!s'$_O1S3`O1S3ag01N2S3bg01N]S3cQ3a!sV&3aO1S3dO1S3eO!&C=$J!&6J$3fQ1hO2S3gg01O5S3hg01OZS3iQ1TQ3cQ2mQ1^g01P9S3jQ3aQ3fg01P[S3k!sH$fO2S3lQ3eQ1hQ!s:%!sw%mO<Q2Eg01Q5S3nO1g01QaS3oQ!s3&RAS3pQ1T!s3%_S3q!s3'S=S3rg01SaS3s!s;'TLS3tg01TkS3uQ3ug01UKS3vg01UkS3w!$eF$VVS3x!tf,yg01W9S3zQ!s<%!th%{O4g01W`S3|O7g01X@Q!t6&Q3vO2S3}g01Xbf0f2Q3kQ2>g01YTS3~O2S4!$OI$>g01Z4f0f2O2Q3~O3dg01Z`!t2$Zf1O3O4S41i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7Q3gf0i287__arith!s<$8O4O>Q2P!yK%g01[?S42!t7$Tg01[\S43g01\8S44!s<%O2S45Q!x}$\XQ1D!z#%2sp!z+1O6S46g01]jS47!s`%Q1ZQ1ZO4S48O4S49O3g01^JS4:!sF&49O3!|9%!$#9%!#Xu%g01^gS4;Q1<f0O2S4<!y|%4<Q3JO2O2S4=f4f1!&O8%2S4>O2i292Hx!}N$9!s+$!t#$4=!}:0E!}:1!sQ$!}:$!|[a3dQ3bQ3c!s/$!{y,22O1S4?!y>%4@Q3hQ!{o1Q3jQ3dQ4?!{Q&4?O2!{b'!{W%!{E$Q!{M&Q!{H&Q!{C&Q3r!z%,tQ!{/$Q3vQ!z}$!zb&4?O2S4AQ3zQ3{O4Q3|O7Q3}Q41!y]%!yQ%!yH&4@f0!y=6Q!y8'Q43Q45!u%$6Q!xD%BO3Q!x?,B!x?1!$Aw+!x1/N!x1%Cf6f1Q4>!#6K%!w{/C!w{0G!w{:g01_Q!wq3HPO4!$G=$p,1SO2g01`c!sK=!$E%,g01b8!sP83Qg01cK!sl9!$HS%g01d^S4D!ug&!ud&!s5'Q!&Qx$g01!ys5!sm3g@S4E!sm1E!sm4hN!znSp,2HFO:g01icS4F!$HG&!%4Z&!$K\49!$KH/4GO2S4HQ4GO2Q!&K%5!s%2;!$L574IO!$H+&!shD!s%$3H!sn7!s$%Q4H!v'&j=Q1D!v$/!#4L3p,2HLO8!yj$Tg01kSS4Jp,1S!}R&KQ1ZO3g01l3!sqPQ4J!$KG,!sq$L!sq'mL!sqL^!$M-14Mg01nc!sfQ!$L-,p+03M!&Mx:p+03R!${j+=!#A%%S!&LN&h!&MG$4NO!&\O$1S!$nA-!sU4W!sU&O!sU$!yg,dO2S4PO1S4Q!sd>!&]}$7O1S4RO1S4!&Nl%4TO2Q!&^X/!s\32Q4R!yj%U!sY&VO!&^O2O!#fnK3V!#E8%T!#E8_U!#E8'S!#E8B!&2=N!uz/UQ!w_BVQ!wQ$!w<7VQ!vv9VQ!v[<!sg1W!t&=W!t&:W!t&9!w]JZ!w]&X!w]`Y!w]+W!w]C\!w]ZY!v8=Z!v8:Z!v8;!se1[!se:[!se7!vuJ^!vu&\!vu`]!vu+[!vuC`!vuZ]!us:^!us7g0208!tw&3HWFO!$jF'!$<3%!&Il+2S4WQ1^!s8,!$`l,9O1S4XO2S4Y!#9V$21M!tB$!v/++03]p+03>O5g022^S4Z!#qG$3^!$`t32CO1S4[O1S4\O1S4]O2S4^Q3_Q1V!so$O1O5!$e$%!s8%^O1Q1TQ!sz+`Q!sV$f0O5!vD$4f0Q1Wp+03XO6!sM,_!sM%Q1W!td$3f!sb$!u&/_p+03@O5!t%/!$bs3KO1S4!$|<$4`O2S4aQ3eQ1!st$_!#Q3$25:p+03a!t&/`p+03A!t&/a!t&'!vj%bQ3!&+?+!sl$6R!sP&!$$R;3aO1p+02YO7!s~,b!$a'54\!u#%cO2S4d!u#$[!si,!t>&7!#v4%3c!t><b!t>%Z!t>/c!t>0!uC%e!t1$b!s\,!t1&93S4f!#TDbZO1Q3`!#Jo%!s7,O!#So'3O1Q3[O2S4g!#Jq8!s['!sS+!#SN$!s4%O2S4h!t/$[!s?&!sr%i!#K6h!t4-jQ!#S0'!t1%k!#KFCg!#KF+!#Mh&`Q2YQ3eO1S4l!uz%3[Q4SO2S4m!#Mh9!uR$4iQ4lQ4S!#Mq&!sX$n!u[c4k!uK,!sy%o!uKDm!#Mk,@g02:HS4p!#Ma%!wq&g02;U!#Sc@q!#N/%r!#NC&`Q!s:+sO2Q!z7ja!z73a!z72fO2S4t!z7I4h!#[%$Q3l!w?d!yd%y!w4Dt!yY5aQ!yQ+f!w|&u!yQ:!t|&!yQ&!yFe3yQ3zQ!y;Fu!u,,S4vO@Q4pQ!xZ,a!xZ,w!xZd3`!xU,!s2$!|e+!xK%x!|eB!xAlk!xAJx!xA-!v:+sQ4wO2g02<nS4yg02=OS4zg02>]S4{!#7c%gg02?iS4|p+03ig02A3S4}Q1TQ2@Q1!&RO%@!t[$P!s9'!$\s%!s=%!#8G'!s5&!#9M&!%/q$4~!s>&!$tn'!sM&f!sJ&!s6'b!s]050Q2E!v4$!&s2+!s$%g02APS5!#@[$B]S52g02CfS53O4S54O3S55g02E0S56Q3~g02F>S57g02G0S58!#fT0!s%a4lO1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5Rg02H>S5SQ1UO1S5TO4S5UQ2@Q!xW$ILS5VQ58Q!s^%WQ4]Q3_Q5SQ1WO1S5XO4S5Y!sU%Q56Q2Gg02JZ!sG$ZO1Q!sG%Z!sG'!sq$2YQ!tJ%[O1S5\Q4cQ3e!s?'!s:$]O1S5^O4S5_!t%2KLQ5X!s|&`!s|-WQ4`!sl,2YQ!sj%aO1S5bO1S5cO4S5d!sX1X!sX&!sM%eO4S5f!t>2L>S5gg02M0S5hQ5eQ5cO2S5iQ!sU%j!sU/Q!y;$N>S5kg02OLS5l!u~,eO2S5mQ5lQ5i!s<$!#=Z%1S5nO2O2S5o!sS'O4S5p!t#2!tI$!sE,q!wg+PZS5rg02QhS5s!uL&1JQ1qO1S5tO3S5uQ5sQ5iQ1ZQ1hO3S5vO2S5w!t/'r!sE$\!s^'2!sa$O1S5xO3S5yQ!sU%z!sU-yQ5uO2S5{!tr1gQ5h!uS$nO2S5|!v@&}!u?4kQ!u~&|Q!uq'~!uR-60!sX'q!t-:XO2S6!vq$4S62!t-<61!t-'63!t-/4!t-CS!#Y%&!wf%65O1S66O2S67!tC&8!tC=7!tC+9!tC/:!tC4V!w;&!{a,bO1S6;O1S6<O4S6=!tm:TO2S6>!tX&?!tX=>!tX+@!tX/A!uuE3[O1S6BO2S6C!t6&D!t6=C!t6+E!t6/F!t6FfO1S6GO2S6H!t6&I!t6=H!t6+J!t6/K!t6E4?O1S6LO2S6M!t6&N!t6=M!{$%6OO2S6P!t9/Q!t9-EQ4zO1O3S6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6XO3S6YO3S6ZO3S6[O3S6\O3S6]O3S6^O3S6_O3S6`O3S6aO3S6bO3S6cO3S6dO3S6eO3S6fO3S6gO3S6hO3S6iO3S6jO3S6kO3S6lO3S6mO3S6nO3S6oO3S6pO3S6qO3S6rO3S6s!#P=%!#er$2S4S6tQ54Q5RO2Q!s1&TO2O3eQ!#=o+!s<$UO4eQ4y!un$5Q5YQ6rg02T>S6u!sN+!#Rt&Q1Wf7g02UNS6vQ1T!s9$T!tD%Q1Wf0O3!#Se$!#LtgWO2S6wg02UlS6xQ6w!#@sB!tV'Q1WO3!#@~&Q4J!s9$!u6%iQ1hQ2mQ3_O1S6yO2S6zO2S6{O2g02VSS6|Q1WQ6{Q3b!#XH&Z!tY&}Q1^!sC%O2S6~!#Xi$!s<+!t//1UO2S70O2S71O2S7!#XQ$W6S73Q6}Q6~Q6}Q7!s:$_S74!s:$}Q3kp-0Q6}O2O3Q3h!uB$T!t+$Tf0!#r8&^!s=%g02XES75Q1^!#wf$O1i2:1y!sM$:!sS%S76!v'%!#Qs&WO2S77Q6{Q71g02XcS78!t4'!s%/_!t@0!s19_!sS&!t%$g02YIS79!tj+YlS7:Q1_!tj&4O2i2;1m!sc$;i2<1n!s1$<S7;!tq&77Q6zQ70Q!ta9i!taFi!ta/Q!t\'Q7:Q1i!tW,!tR%!tM'<!wu$hQ3mQ6yQ1Ug02ZPS7=!#I2%!s%%2mQ2m!tD:3i!t>&2mf0O!#_l&3S7>!|A$U!wB'UO2O<OBOBO<O6g02[5S7?!uo$0!#P'%!y}&7@!z3&!s?-71!$/L&!s+%Q6}g02[]S7Ag02\9S7B!sq%f1!}8$000i2=2Ha!t[$=!z+$A!s}'!sr/12=!}aCg02\]S7C!}f9!}}FZO2S7Dg02]AS7E!}}/!sc?6wQ3zg02]hS7F!s7&10Q1:O1O3S7G!sk&!~l?!}S/aO2O2!~q'i2>6__sat!s6%>i2?!s6%!sm%?O4O3O6O8Q1~Q3o!''a$7HQ7H!#g~&?Q7HO1S7Ig02^KS7J!#6$%hQ1OQ1gQ6tQ!#ME$jQ!#M@g!%U&$7KQ!#M@=g!#M@4!s]&L!#M@:Q51O3Q52Q53O4S7MQ5!z?$NQ4]O2O1Q3_O4g02_QS7OQ7Hf0O2S7PO!'Q{'2`3S7Qf0O1Q6tQ7MQ5XO2O3O2i2@2bs!z;$@O2!#9i3Y!#9i0ZQ6qQ3kg02a0g02aV!{^%!#:T%!#=5%2S7R!s9'XO2S7S!t#6Z!t#1_Q6pQ!#:e-dQ3eQ4~Q4~f4Q!#:`$4~!vQ$GQ1TQ7K!#:`+g02b<S7T!%Q|1!#Q4$O2S7UO1S7V!%Gv&mQ7U!s>%WQ7TQ2sO1S7!%H<'tO2S7Yg02baS7Z!#{417[Q!%Go%Z!s7&\!s4&4L!~U1S7]Q7Zp!#|a'7^Q3=Q!sU,K!sU3_Q!#3j$39O2S7`Q!#3b'39!#3b'3:!s\3a!#36%!#3[$39!#3[+!#3U$S7b!#3X/!sh0!sF$c!tF&1`O2S7d!tF,1`!#5C+a!tF3e!tF01`!tF5f!tF0!sh0!sF$g!tF&4!y8$h!tF,4X!tF+4Y!tF3i!tF04X!tF5j!tF04YO2S7k!tI1l!ui'dO2S7m!ui-d!ui,e!tI3n!ui1d!tI5o!ui1e!ui3p!z\$!#7i0g02cRS7qQ1Tf!zR$r!#BVGg02d0S7s!{w$3O2S7tQ6xQ7t!#BVAi2A4__x1!u%$AS7u!|`+f0!|_%1!s>$vf0!#5%'4!#N:$7wO1!#7:&B7__sat97!s7$Bi2C!s7&8!s7$Ci2D!s7&9!s7$Di2E8!#7]$0!#7o$Ei2F!s8'!s}%Fi2G!s8'2!s8$Gi2H!s8'3!s8$Hi2I!s8'4!s8$Ii2J!s8'!u`%Ji2K!s8'!ul%Ki2L5cstr!tI%Li2M4cstr!s4$MQ4JQ4~!#EK3eO1S7xO2S7yO2S7zO2Q6|Q4~Q7z!#EF/4~O2S7{Q1^!sC%O2S7|!#EF$!s<+!#EF/!~l$}O2S7~O2S80O2Q73Q7{Q7|Q7{Q80Q74!s5${!#E<%7{!#E<A76!#6#$!#li&~O2Q7zQ7~Q!#Db^!#Cu-7yQ7}!#Cu_!#CD-7xQ1hQ!#C?M7>!$=|,S81OBOBS82O<O6Q7VQ7WQ7XQ7YQ7[Q7]Q7^Q7_Q7`Q7aQ7bQ7cQ7dQ7eQ7fQ7gQ7hQ7iQ7jQ7lQ7mQ7nQ7oQ7p!~q&!w_$83!~q,7}!#C`+~!~q284!~q07}!~q485!#CV0~!~q286Q!~q5Q!~b,g02dSS87!~g8!#CnV7DQ7E!#3,+S88!sVBtQ3zQ!#CI'S89O7Q2TQ3uO1!tO;!szJ!#DX'<O3S8:!t0+;O7S8<O8!#4q:!#4i$!yL$!}:&f0O2S8=Q1^f0Q1aO2S8>!$%C+Zf1O2S8?Q1^f!$>P&S8@!wN-A!#5C-5O1O1S8Ap+03nO!#47$!#5+$B!#52$!#5#$!#4s$!#4g$!#4[$!#4O$!#4C$!#47$!#4'&N!#4=&!#6,$Ni2O!s8'!t$%O!s+$L!s+$M!#FP-!#FH-7IQ!#F;67MQ5\O2S8BQ4c!#D9$eO4Q!#D&+Q!#C}0^!#C}$!vd$!#Cw6_!#Bv0`Q6oQ7!#T^&7SQ7S!#W?5`!s[1dQ6n!#CS/!$&3,fO1!s0,f6!#Ca%!sB-!#WJ'!#GQ&!#WQ,!~KluQ!#;%$f!#:~'!xWe!x3/Q4J!uJ-!#94&!s8/!#W[0!s?'O2S8CQ1^!sc2S8D!{7%!sC4~O2S8E!#9:$8CQ8D!s+$EQ74!s/$C!#9:%8C!#9:D!wf6!#Rp&!tm,!#9O%!#6{q83Q84Q85Q86p-0Q!#9Y12@Q3ng02e7S8Fg02ecS8!#LD%fLS8HQ1TQ5<O2S8IQ!s?$Q!s:&:O2S8J!s:04lO2S8K!s:03^O2S8L!s:02!s:$M!s4'ZO2S8NO3S8OO3S8P!#tm'g5S8QO2S8R!tu%Q8F!tR1;O2S8S!s:'!t[+!tP2`O2S8TQ!t+%U!#OY%!t#%V!t#4!uH13eO2S8WQ!s]%!s[&X!s['R!sdB59O2S8YQ!uI%!sd&Z!s['!sm+!tS+Z!#:L&!#QW3!#FO+gaS8[!t1$!s+4!#WW%f5Q!#Fq$4O2S8\O4f5!sG&!s=%3O2S8]f5!sV'O4!sI$!sC%2O2S8^O4f1!t/F5O2S8_O4S8`!su/S8a!t+1S8b!#HG'!#<^8g02h?S8c!#<cSg02hcS8d!uU$sQ1TQ4[O2S8eg02iFS8f!s?,1nO2S8g!#Z,&UO2S8hO3S8iO3S8jQ7E!sO'1Q2C!#35$k!#ZBG!tM%8k!$3g&IO2S8lO3S8mQ7EQ8e!#ZC'S8n!#=x'!#?`9!u{VQ!uv0_O2S8o!tZ'>O2S8pO3S8q!tZ$!uHJ!u/%o!u/-r!u/xq!v?0!sSBj!tc4s!tcC!#C7B3z!tL-!srf!v}'S8t!sugo!tiJ!#F,\!u$-u!y&G!#bc-38O1O3S8v!wX-w!tyYg02iiS8x!sB7f7O6S8y!y3H!tY,!vQ~!w\'S8z!{EH!tcM!~DGtQ3{O3S8{!t&$i!tZ+|!}WD8!sH,<O8!s$7!#J6@i2P4__x!#F^$Pi2Q4__x!#Dm$Qi2R4__x4!s4$Ri2S4__x!$JC$Si2T4__p!#Xg$T!#?k5!$a9&f3Q1if!+5%%8}O2f!&=c%1gf4!#6V%~f3O2S90O2S91!s`/3>O2S92f5!sY+5!sY%93f3O2O2S94!sV,4!sV$f5O2S95!sV+1if3!tL%96!tL%O2S97!#Q[$f6!#Qe&f8O2S9!$^'%f7O2S99!#M%+:O2S9:!sz&:!tR$!&&G&9;Q1Xf<!sB+1if8!t>&<!sL+Q1XQ!sf/>!s@-!s:$9!#X7$9=Q1if:!sf&>O2!s\$!tT';O2S9?Q1^f;!#NW%!#Sf-!s+\12A!s+$P!s+$Q!s+$R!s+$S!s+$Tf0Q3D!#l0,!#kj%!#f+$!$RA+f!#Ov%f?f@fAfWf^f_p+01Xp+01\p+01lp+03kp+03lOA!#J`iN!s+$!#Oy[7NQ4`!#OnEc!#OnAd!#O90fQ6m!#O9/!$QW/!s/+f5!#O7%!&3h+!#O6&!sI+!#O5|!$S6'!#O4u!uG+!#O3&!s7-!#O2%3DQ1^!sO1S9@!|;%!sB3~O2S9A!#Nv$3DQ9@!s+$AQ74Q3D!s%$kp-0Q3D!#NvD!wK4!#{+&!$j?'!#Ns~85Q!#]\$!#Np3!#K:,T!s/'M!#M{0!'Wa%2S9BQ8NO3S9CO3S9D!#KP&9E!sq&9E!#K>-!#^h'!#Ip8!#J;6`!#K$'8\!#J#/9F!#KD$]O4S9GO4S9H!#J#A!#F}c11Q1K!um%IQ8pO3S9J!#FwS9I!#@`+9K!#<FC!#A&Y!#`[C!#>/'!#L5-22O2Q8hO3S9LO3S9M!#?I/S9N!#A1~!v7+S9O!sVA!w<&!#DI,9P!#A4e8gQ3{O3!tZ$L!tZ+Q!#H:b7EQ8g!su+R!#A^9!#AT@!#AL$!#AD$!#A<$!#A4$Q!#@{79!#@j$!#@V$S!#=M+!#@L%93!#>q'!#eb,!s6$U!#>D%2Q1if4!$/x$2S9V!&DA$9W!#et-6O2S9!s3%gf6!#AY%Y!t%+Z!#A/+hO!sv$6!#?4%[O2S9\Q9XQ1X!s+$^f6!#?,P!#>g=f0!$c|,!#>U8!#:p+@!#>T<;!#:$i!#>TeX!#>TEe!#>TAf!#>T0jQ6l!#9Fk!#91%!#os1!#7[%^f1!#7[-]!#7JB!|\F!#73%!+Z-%2S9^!|l+_!|l+!snAt!}L$!#5Y&9^O3S9`!#3U&!}BH!ul&8?Q1Yf1Q1gf1!|Q%!$%g0!zf&!#i%-!#F5++03jO3S9b!t,$!#A+l1Y!$1<&eO2S9c!s4'iO2S9d!y46j!y41pQ6kQ6vQ2>Q3~Q2>!%3l&Tg02jMS9eQ2>Q1Tf0!$sx+Zn010!s#$20000S9f!sJ%g02jkS9g!&Qs0!#m8&O2S9h!$ji,9i!sx<O2Q1ZO3O1i2U1b!wJ$U!tr&2G!tr/Q9e!sk+9f!s]+!sX%S9j!$<:EkHS9k!z\U4jQ6xQ7D!y^'6!$G'B!ua+O3g02klS9l!yQ%!$;K&!uK81Z!uK+eS9mQ!v{8!#nQ$9n!v{/og02lIS9pQ1!vP$9oQ2GO3Q1!$y0+9h!z|'!s<0nO2!sZ'i!sZ$!sJ%g02ldS9qQ!t6/!#3]jp-0!#mi:!#Ew,!#kU1aO2S9rQ!#Ed$s!#Ed't!#Ed&t!#l[83dO2S9u!s^$!sY&v!sY'v!#jW2!#586!#EW$w!#EWv!#Bc%!#E9N!#~e+9xO7S9y!#@QB!#E^D!#7=B3z!tD/z!#FUC!#cHf!#D_,{!#GLZuQ8yO7S9|!sgZ9OQ!#b798O6S9}!#_}g9^!#Eo6~!xDD!#;TI4j!t$$!#;F+!#`HP!#Er:!s+$Ti2V4__p!#@$$V!~39!#^w'0Q1if2!#EM%!#`-&8~f0O2O2S:0Q4FQ!#_8$93!#_#%:1!#^h%2O2Q99Q!#^k-9O2S:2f:O2S:3Q1XQ:2f<O2S:4!t>&8!#Er'9!#Er$:5O2Q:2!#5S-1gf9f:!#]z_!#]nC!s+$Vf0Q3?Q3K!#F?@!#?$-f=f>fUf\f]p+01Vp+01jp+03i!#?A$@!#9<$!s+$!#?>eO4O6!#:072>!s7$o!#>M<:6!#:R+Q9gQ!%CM0:7Q!#:3':7Q3~O3S:8Q4M!#:%%4MQ:8!#9i'mD!se1!#FFn!$78<!|s<!#5B+9z!$4kG^!$4h&:9!s3&!uz$:!yE/!#^R,f!zV$;!x9sS:<!x<2!x4%:7!x4>=Q!x70!sd+!#E6%oO2Q7R!sB%!#E81p!#E80qQ6j!w~~!w~R!#CrU!$HE%!#Cr+!xiG:9!vN%f!#Cz$Q!#Cu&!xh/Q!xYs!xR-c!wd;qO4eS:>!wg-wQ6i!#g8%9n!#7J-p,1SQ5tO2S:?f!'4;%1gQ9!$F_%:@Q4bO!%@?&4!#D;~!#D;39r!#C[&L!#bs$:AO3S:B!#CX$:C!sV=MQ9BO3S:DO3S:E!sV&F!sV&!s/,C!s/4!sJ8!$06@!#ce/9Ff2!#R}+!#d&+af3!$-c-!#c_|9^!#a7/18O2S:G!#a:$:HO3S:I!#chT!#T>&!#A3D!#eh]t!#eX$:!#eX19x!tDy!t6%!uQ+!sSBI!#HU0:K!tcE!#EY[88Q!#E>i!#i\+!#P@$:L!#EN':H!uB+M!#I1b7EQ:!#FE':N!su,!x{_!$3Y$!#4G$OO3S:P!#[%+9^Q:LO3S:Q!{+I!s[$:Q!us+!t324XO2S:RO3S:S!u=+T!#G_2!#G[^!#GSG1Q96O2S:U!#GO,1O2O2!sI/3>O2S:V!#fy+!sI32!$$:$3O2S:W!s:&3Q1if5!#f|&:Xf!&E^'!#G~$7O2S:Yf8O2S:Z!s=,4O2f:!#8`&f7!#H&$9<O2S:[!sI&!sY$\!tL,7!wx$Q1gf8!#H|$]!#9H':]!#Hk%gf7!#d2$2S:^!#HTQ!#HHZ!#HD?p,1Sf=f>f?!#HD7>!#=Vq1gQ9n!$qY$:_g02mdS:`Q9nO1S:aO6!vk+!#Bd&WO2S:b!{q&c!se$d!se&d!#=F+d!#=F%e!w2$b!{;&fO2!#aU5w!#CC0zQ6h!#>Z7!v],5xO2S:g!#>_&:@Q4e!#>T~!#>T=8WQ:!#z6':h!#=>&!s/=!#>^+uQ:B!s`&!s|7A!s|+i!sa7E!sa1:i!#>XT!#{g3!sG%_!$FA0!#>w$]!#>e[:K!#<_JlO3S:j!#;O/S:k!#=}~!#lZ+R!#:1$l!#>5%!#^#1:n!#=$A!u+$:l!#@$~Q:m!#>bS!t`N!#>=<8y!#}-~!tq+S:o!#?PG!#>`D!#>3qxO2O3S:p!t|$!#=z'!#=%~!#=%6:U!#L~+f0!$=u$:q!#U3$r!#<a-5!#=+%sf!%x3&gf1!sV$f5!#=3,9Yf3!#6=%Xf6!#<p03O2f8!s7%:\!#]w$tQ:[Q!#<J1xO2Q:]O2Q!#<#~?Q3K!#]@C!#8i'!#<#~!#<#1:_Q!#;g7\O2S:u!#:B%vQ!#;\&!#;Q%u!#;Q%w!#;Q7z!#;Q0{Q6g!#|6~O1Q!#{yD!#Od`p!#Fb$!$y8+!#7w0!#5]Vp!#HI0RO3!#HFM9^Q:O!#K;%!#H,&!#}'Q!}F&V!}F$!}21!#@%&x!#Fz$!#E-$!sB&2!#Ec'!%i6%:y!#fu/!#}d,!{V%!{9'>O3!zyr!u8&vQ:f!z[&cQ!zP:{!zP1}Q6f!zP~!zPI!$&fV9`Q4jO3S:z!xc'!$&fXQ9a!#z'+!x+7Q!$&Nv!$&C+|!wl8}!wl060Q6e!$&@7Q9eQ!$%r&!#}p%!$%X/:{!s3/|!$%eD!vD$!$%`,9jQ!#~r'!#~]/:}!s3/~!#kX,~!#~e3:{!#~e6:}O!#~e&:|!#~e,Q9qQ!t+/!#Iu}!#HU'9s!#Hi$;0!s:&;0!#HM-S;!$3o7!$Dh/!#HJ/4Q8\O4f4!sC']f4!$hr/!s40S;2!|0D!#|`C!#|3f!#{^_!#zu86O6O7S;3!t#Z9O!#|_$;4!u2D!#z\O!#3<,!#Cxc!#Cr<4FQ!#Xs,3IO2!#Xi$S;5Q::!#r+%5O2S;6Q;6Q!#Xk$:Yf:O2S;7Q:Y!|=/1gQ1gf7f8O2S;8!}3-;9!#C3k!#yP@!#yF4!#yD7jO=S;:!#62p!#yBA:~!#t4<;;!#53'eQ:7Q!#tw3:=Q!sJ0!#tU2~!#tU;60!#tU3dQ!#o~-62Q6c!#<M~!#<M~6wO3S;<!#<MeW!#<H~!#<H:61!#<H662!#<H04Q6b!#<HNWO2S;=!}4/>!#<Cd!s{$?!s{/@!#<>+;@!#<>3;=!#<>6;?!#<>';>!#<>1!t+/!#<>}!#;m,!#:r~!#:rp!#:;D!#9tr!|c-!#9t}!#9[$!#9Q'!#9G6;8!z;&A!#99rQ!#8P~!#8P5;@!#8P=B!#8PEB!#8P<63!#8P<4!#8P3a!#8P08Q6`!#8P~!#8P~!#^n$65O2S;CO3S;D!#8[d65!#8[~!#8[;7!#8[78!#8[0:Q6_!#8[M!v7%E!#7^-F!#8[c!s{%G!s{/H!#8[,H!#8[4E!#8[7G!#8[+F!#8[2G!#8[~!#8[~!#8[~!#8[~!#8[?D!#8[~!#8[P!z;%I!#8[~!#8[~!#8['H!#8[=J!#8[EJ!#8[=9!#8[<:!#8[3^!#8[0=Q6]!${d/eQ3eQ50Q50f3!#{j%5!x#%!tA$7L!%K[~b!%_^/;K!${Uv50!${O'!s1$!%KU/50O2S;LQ1^!sN'S;MO2Q1XQ!s<,~O2S;N!${H$;LQ;M!s+$NQ74!s/$L!${H%;L!${HD!w/$!${<%50!${6~!${6,!$DZT8<!#3h+!%WGJ!%W='eO2S;OO2Q!%Vy4b!%Vy/;Pp+03mO2!xcj!$n8a8B!$n8G6<!$n8@6=!#=i0?Q6\!#B]~!#B]~8hO3S;Q!#T/eU!#BR~!#BR;>!#BR7?!wg1AQ6[!#T/NUO2S;R!#AU-S!#BRc!s{%!&Xs-;U!#BR,U!#BR4R!#BR7T!#BR+S!#BR2T!#BR~!#BR~!#BR~!#BR~!#BR?Q!#T/~!#T/Q!z;$V!#BR~!#BR~!#BR'U!#BR=W!#BREW!#BR=@!#BR<A!#BR3Z!#BR0DQ6Y!#{$~!#{$~4kO3S;X!#8Pd3[!#8P~!#8P;C!#8P7D!#8P0FQ6X!#8PM3[O2S;Y!#7S-Z!#8Pc!s{%[!s{/\!#8P,\!#8P4Y!#8P7[!#8P+Z!#8P2[!#8P~!#8P~!#8P~!#8P~!#8P?X!#8P~!#8PP!z;%]!#8P~!#8P~!#8P'\!#8P=^!#8PE^!#8P=E!#8P<F!#8P3W!#8P0IQ6V!#eY~!#eY~3yO3S;_!#8Pef!#8P~!#8P;H!#8P7I!#8P0KQ6U!#8PNfO2S;`!#7S-a!#8Pd!s{$b!s{/c!#8P,c!#8P4`!#8P7b!#8P+a!#8P2b!#8P~!#8P~!#8P~!#8P~!#8P?_!#8P~!#8PQ!z;$d!#8P~!#8P~!#8P'c!#8P=e!#8PEe!#8P=J!#8P<K!#8P3T!#8P0NQ6S!#Iz~!#Iz~4AO3S;f!#8Pd4?!#8P~!#8P;M!#8P7N!#8P0QQ6R!#8PM4?O2S;g!#7S-h!#8Pc!s{%i!s{/j!#8P,j!#8P4g!#8P7i!#8P+h!#8P2i!#8P~!#8P~!#8P~!#8P~!#8P?f!#8P~!#8PP!z;%k!#8P~!#8P~!#8P'j!#8P=l!#8PEl!#8P=P!#8P<Q!#8P2!&vk%Q:>g02nE!s?%O2O6!s$gg02nfS;m!tQ/!&x5%UQ6sO3O4S;neQ;ng0303Q4z!t~,hQ7!/#a%4!&yw,!&xv'!&y\+!sA+!&zL&!&{/+!sA+!&{w&!&|Z+!sA+!&}J&!&~,'!&~[+!sJ+!'#H&!'$'+!sA+!uG'!'%c+!sA+!'&K'!''-'!''\'!''y'w!s\3!',t+!'-~'!'/^'!'01'!'0l'!'19'!'1|'!'2N'U!xI'!$u,2!s$YS;of0O4Q!x;+hQ7MQ;oO4S;peQ;pg031GS;q!zI$!'Q^&kQ4NO2S;r!'ZO=kQ4OO2S;sQ4QO3S;t!sG6TO2S;uQ1!sG$v!sG6VO2S;w!'Ro1S;x!sQ52AO2S;y!sr&z!sG6BO2S;{!sr4|Q7!sa$}O2S;~O2S<0O2S<1O2fEQ;qQ;tQ<1fA!s1$vQ<0f=!s1$xQ;~f<!s1$zQ;}p+03e!s4$|Q7Ap+03dQ1M!$x}$!s$%!t`,!vU$Q!&o7'k!&o7hhO1!s;+!%zI+!&o4,hO!&o43!sZ&!&o1F<2Q5WO2!xX1;s!u@&<2Q58Q5PO1S<3!sL4u!sL-\O2O1S<4!sG0w!sG-R!sG%5!sG0yQ!sX2{Q!sH$7AO2!s$,S<6eQ<6eg031bQ<2!xg&@Q44Q1Tg0330S<7O2S<8Q!'wt$<7Q1hQ5WO!~N$!s=0WQ<3!s=54SQ5\!s=6UQ5R!sk6L!sT81S!sT&EQ<8!w?1S<9O3S<:eQ<:Q;qQ1XQ3=Q1^p!'Wu0!s%~!s%N4IO1!s$AS<;!sIC!s$?S<<O1S<=O1S<>O2S<?O!$w<$!&fT'PO2S<@Q1^Q4PQ!sJ%AO2S<B!sM&3Z!v[$!|P&3fO2S<CO2S<D!sG'GQ1!+d'+!si&EO2S<!,<R1!|v'i!tg%GO2S<HQ1^Q<GQ1JQ<;O1S<IO2S<JO2S<K!t-'!&,g0!t-%LO2S<M!t-1f!t''2S<NQ!&V<'iO1!t,$!v#$OO2S<!ui$Q!sc1b!tk1RO2S<S!tk$!#~i$2Q<=!sA%TO2S<UO2S<V!#5O$<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2Q;qQ3=Q<?Q!&w]4!,Nx%S<]O1S<^!tY&2mQ<]!s>%_!#ISgQ!$2bW!%'D=!$e?83O6S<`O7S<a!#H4+!#G4HTS<b!#Ft&XQ8=f!ut$cQ8?!#F#3TS<df0Q3?p,1Sp+01m!$tzs<^Q!w@~!w@\<`!$zdA!&+S0S<eO7S<f!#V1K!']U'!|p%!&'H'<h!x2I!x/+f1!{0$gf0!&Ae+S<iO2S<j!&hj$!t0%k!xK5f0Q3=!xH|O4Q;qQ<BQ<\!s/$@Q<A!x\~!x\`!wt@!%He%GO2Q!%%@/<`!%%@,!x^ADQ7Eg034>Q!%3`-1dO2O3S<l!#[sN!xh,Q1YQ4Gf0O2!%2H'ZQ2gf1!'#h$<m!#\+5!xb$;!+#g&21!~,~!~,~!~,u!#`S%!&Qe5!s]@<lQ3zQ!}t+!}qWf0!&LP'^Q<m!}d$!w}8!x\$!x$$O2!x/}!}l&DQ<[Q;qQ3ZQ<C!xCkQ<bQ!#9F$\!'dI'+01S!zC~!zC`!z@Y!y~C6xQ8h!#3J&!#8}Ny!y|J!ys$G!&/h%UO3!#8T$3f!yn1f0!wJ-41O2!wJq!y^&FQ<Z!y^$GQ<E!y^u!$zQ,+01Y!#@'~!#@'~!#@'s!&aH2S<!&kC+!#?HY:q!&Ar&<oQ!#?4:G!wV~!yk,KQ<Y!s/$HQ<J!ykt1^!''<+!/p,$<pQ1aO2Q<pp+03o!y|~!y|~!y|X!'0f/!#FQLIO2!#;X[!'02$^f1!sm$!#;P:1ZQ<p!wY}!z#&MQ<XQ;qQ3DQ<L!#4ltE!&BJ-1]!yn~!yng!s%/!%]E4!%uq'9DO!&~0'<q!sP&!&Yg/!s/$!sA+!sJB!%<C+!#`z/!#}]'!&YLC!&9Uf!&;_WJ!#JL0!sSAMQ!&Yr1<!&ykD!&Yr[yQ9NO7S<!&y9C!&W^D!&V~D!&VQ,<h!#w`0!#wbYS!#3;0!s%-:0Q:!&p#&:sf!%N:%9V!%XG$S<tQ1X!#wu&gf7!%Y;$<u!&n;+f9!sB&4Q9[!&nT/:!'S%$gf8!&nT/!%Xc$1^f8!#I/0!#xbf!&ml7!%XY76!%<S-@fAfBp+01Yp+01]p+0!#p8$lp+03m!%XUr!#6$%QQ<W!s/$NQ<Pp+03`!#4+m!%^U8!#420g034a!s-%5J!sH$UO2!&Gf&_O2S<vO3!&Gh,<w!#3k&!s/\!#4IA!'1pCQ!'/8E!~dEs!~d]!#4A?8g!'G500!+\9$3!#S$4!tFRu!%fdG!sd;z!#d?:9O6S<!&&|F|!#@_UO!#@_,!#4nkB012Vi2W4__p!$xC$W!{S<91Q94Q97Q1Xf8Q1^f4Q!+LF$Q:!#5'%f<!#[J%gf6!&Df'7!$lz%Q1^f7!u=$!#4Jp!s+$V!s+$W!%I|'4W!&{JI6!#4\&fI!#4^'!#4Y$O?!#4TwVQ7A!s/$SQ<U!#JWwb!#JW0yQ1eO2Q<yp+03n!#JW~!#JW~!#JWV;!#JWWT!#JW];O!#JW'T!#JW@y!wY}O4!$%}1!$&%'!#uR%g0363S<z!$&'%l!$&'_<GQ!$%w=i!sN,R!$%kI{Q5OO2S<|!#bm%|Q<>!#A8&!#wd'<zQ<{Q5PO2S<!'\u%<}!sO>QO2S<~!sO&~!$W@%!sO7[O2S=!'zQ%=0!sx>]O2S=!+pd%=!#P7$!sO9aO2S=!#e2%=2!sx>bO2S=3!sO&3!#8?$!sO76;O2S=4!sO&4!zp%2!$'^1O2O2S=5eQ=5eg037=Q<!$61$4!'b9$O2S=6Q47!'bG%5OQ<>O4S=7Q2@Q!s@0P!s@&8!s@4QQ3fO4S=9!s@4[!sZ&:!s@4]Q<IO4S=;!s@4a!sZ&<!s@4bQ<OO4S==!s@36;Q<TO4S=>Q2EQ=6O1S=?!yu3S=@O2S=AeQ=AQ1MQ7AeQ7Aeg038L!{h&m!$2mhjO!$2mAj!$2m4!sZ&!|$FQ=?O2S=BeQ=BQ;qg039[S=C!$9:%l!uA&n!uAik!uACk!uA5k!uALS=DQ47g03:iS=EQ2>Q5uQ2GO4S=FO4S=GQ1XQ!uQ-!sU$Q!sP&y!sP&HO4S=I!sP?v!sP&JO4S=K!sP?!+E%$`Q4]O3S=LQ3~O4S=MO4S=N!s^B!+EH$!$Mx%3S=O!sc&PO4S=Q!scE!$F9&WO3S=R!sc&SO4S=T!scEWQ65O3S=U!s^&VO4S=W!s^D65Q1UO3S=X!s^&YO4S=Z!t>EUQ3[O3S=[!s^&\O4S=]!s^D!+Uf$3S=^!s^&_O4S=`!s^EfQ4?O3S=a!s^&bO4S=c!s^D!,/O$3S=d!s^&eO4S=f!$13$=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=nO2S=oO2S=p!$1G$!#6~$4bO!%zI$?!#B2$!$1W4!-X&%S=qO1S=r!s^&2mQ=q!s>%s!#Aa~!#AaA!$0u,!#~iD!&$%,!$1GH=t!tg&<c!um&:y!#A:6S=u!$1E/oO3S=v!#A9pQ=rQ!w1Q!#Gr,!w=-!w1]!$0TI!&NB%:!#EHV<j!#N&%1!&'\%e!$&K:=!w20w!w2q!#E2%!$;[$gQ6tQ=D!&H1$=x!&,T/Q=x!tw,O2eg03<5S=y!sV$uO2eQ2>p-0Q4:!~'&=FO3g03=@S=z!~L02!sG-S={O4Q!sl%={O2!$UX,101eQ=GeQ;qQ=IQ=p!~$-e!~$&g!~$%!yFT!#NF9=tQ!{E%!#xd0[!#N5s!{G~!{GIn!{GJp!{G^o!wi$x!{@>G!w,~!{B<\O2S=|!{B2|!&?2$!{B&!zO&5y!{=7HO3Q!{8;HO3S=}!{8,}!{86I!{8%KQ=o!%T/%!'-\4k!#9e$!+=m$!%N&$!tv$!sP5l!sP$>0!#ZO%!&Q;-!|=+=~O2S>!$=<%Q=~!sR,S>!|Kl!$g|~!$g|~!$g|~!$g|B!'IN%!'$#&S>3O!$h#~!$h#;ZQ;8!$gor!&'Y>8!#n+-CfZfafb!~`$p+01op+03oO=S>4!~mqS>5!#6wq1!#mc;Q<v!#mA,>6!sE&>6!#lc-S>7!#y}+w!|/e!#wvD!#wWg~!{CI!%3X+!&h4&!+4y'>!#wg|9SQ9TQ1Xf7Q9WO2S>9Q9ZQ9\!#6?'f5f6O2S>:!#5\+!#i<d!#v`E!{Z1!{T+_!{Y+nO;S>!'%=s!#8@&ZO2S><Q:`Q=~O1S>=!-2N$!#;c2iO2S>>!sU&?O2S>!+>-$gQ>>!#9,-A!#;l,v!#;l6J!#;l=JO3S>B!#;l'>B!#;l5K!#;l$NQ=nQ!$`d$!#D%%a!#=K$4^!#;3%!sA&!#UU$2S>CQ1GQ2>g03>JS>D!tP+1OQ4aO1S>E!%`~$3~O3S>F!#DlV!~r9Q1!$Ymp<e!#iw,!&]t\!&r:2`O2S>GO3S>!&uH'>I!~$G!si,!w-$J!~32!$DDIXQ8=Q<i!w~+!z<$f1!tf&KO2S>LQ!#M/&4]!#@b,!}B,!&QU$!#M$$!$DcqQ;qQ>CQ>F!x94!'Lt1!vPA>GQ7EQ>J!$11'!v69Q>C!'L8&g03?JS>M!#aG+aQ3e!#B{mQ!#Vsb>I!#IuPcQ>L!#Im4Q!#V'~!#V'~!#V'c!|T%>H!+#$$>N!#V9dQ>K!#:c5!w1-!#V&qQ3bg03@_S>O!'oH&!,ht%!%,s,hO2S>P!,8H+>OQ2mQ1Yg03A9S>Q!s`+!sX'4h!,hxk!%0t$!,hmD>Pf!,8W+1!,h3&4a!,h+-1gQ4aQ7xO2S>RO2!,^J$:f1g03A[S>S!s[-;Q1<f1O2S>TO2S>UQ1^Q>TQ>RO2S>V!#5A$!s<+!s~%1h!#rC%>WQ73Q>UQ>V!sJ4!%yD,hO1S>XO2S>YO2Q75Q>UO1!%yr@>TQ>!+sN&!tg%ZQ>RQ>Y!+WU9gQ!+WUDg!sS&!+tL5g!+tL9>[!vB$a!+Yz&aO2S>\Q7xQ>XQ81!+sR$f0O4Q>W!#ei5!/;w%S>]O1S>!$pB,>!$pB$>!$Y\i1!%B?V!#=+V>HQ!&vBL9^Q3zQ>N!$5I4!#>OWt!tI0S>`!tLG:J!#=xK!s+$!%D:&!#=v%gf0!#=s%a!$gK$^!%DN$>!{k,!sQ%!'gF$Q1^f2Q:VO!&hg9!||&?O2S>bp,1Sf=!#[}ri2X3Hx!#3#$X!{4&!,s[%O8!$&l2Q!#dH$!uX%cO!#d[,!#@K,!~_$!#Eo%Q!#Ej0>cO1g03BBS>dQ2gQ4]!+-d%!#Ey%!#\~%!#Gp/=LO4!#H@4M!#H@=MO3S>e!#H@+e!#H@5N!#H@$QQ=m!#]-%!#\n'!#\q->0!%F-,>f!#HT0!#vK,2S>g!uh3mQ1Of0O1Q!ub%!%=O+O2O1S>h!uj-!w6$!#]Z$XQ!#]R/!t-,i!v}/g!v}8=~O!-uJ'!#Ik'j!#Ikl!#U_D!+T%+K!'eM$>k!#Um'l!sS4JQ8P!sE+m!sE-U!s:&n!#VH&l!s/4!sA+m!sA3!t-,Y!#W<-o!sW4n!t_7!$Sg&9CO3!'2L:!+Tv,>k!sM3!th6o!$F;:!s$3S>p!#XrN!$Sqe!$RVD!#bg~!#bg+!#Zl~!#Zl7!sH;_!#9kB>3!#m\Az!#[E1qO!'ds5O!$T<z<tQ!&i/$3O2S>rQ98!s%$!+CT/7Q:5!+Cp+>sQ1XQ9?!sC&;!$Sw-S>t!s=&!#\0&if;!'D9&>u!s\$!#R8,;f<O2S>v!#8h'>v!#4q-w!#R=2!s+_!#]=sBfCfD!#eu1!#]G,!#f#$AS>x!wl$!#T3pgQ>j!#J+`!#XN$4j!#J+C!,gS'Q!#T-,=~!#Kp'!#g^~Q!#g&~!#g&~!#g&&>q!#fJ~9TQ!#f@1>:!|N/y!#f?iQ!#ePrQ3bQ!#S,,!+CW'!#S2/!u>,z!#S74Q!#S28!s95!#S<h!|6Fz!#S<+S>{!#S?+>0!#S?1>0Q2m!uj+1S>!/uG%p!-[J$Q!#SD'!#zn4m!v-%}!#Qi%~!#Rp+>}Q>|O2S?0O2S?1!#C}%!sG1!vp,?!#Se$?3Q73Q>~Q?1!sR4!#R6,!s]&1S?4O2S?5!#Sj%~O!#SjG>ZQ?0Q?5!#S__>[!uX$}!#T`&}O2Q>|Q?4!,+>Q!y67S?6!#Sn,?3Q>^Q>_!#~2w!tr&!#DM&>k!#EB$?7!#Da3WQ8O!#Ea&?8!sE&!s/,7!s/4!sJ~!#EdK?9!|r+!'/r48\f6!'h{,2!'0776!+q6%6O2O4f6!'Qi+6!'Qi7S?:!#W+v!#lA':GO3S?;!#W:S!sg%?;!':2$?<!#WH4!#:?:!'iH_fQ1TQ:L!&Px$?=O3S?>Q!+@A+pO2S??!u=H!u7&?!'Tc$?@Q!$v&-!'R]~!tnJ!t`%!'T?d!'UOB!v^%!'Smd!#BiE!up,!$kF]:oQ!$k'F!xjF:G!$$%'?=!th'!s}_!$G`%G!sr3!#MM:!#_eG?>!w`+!#MB0S?A!#BPZi2Y4__x6!s4$Y!#B^%B!'Tn<1!#`\-f3O2S?B!#`[/?B!#<i-CO2!'Jq':U!+k@$!sb$6!'8a$!'k$-9Yf7!sF%<u!'Ts%!'TO,!'kA&!sp$Xf7!sF$:3Q!+3g$9=Q9<!+jX,!'jB$Q1^f9!${n$9>!#?^%!#M\KS?D!#DcKY!#Di$!s+$!$4]?!1x+/Q>b!#Mw+=fEfFfGp+01^p+022p+041p+042O@S?!#EL$!#Ejk!s+$!#cX8><Q!$+A'XQ!$'{/!xF,F!#_VD>?O1Q!#`W/!#cC3O!#cC6P!#cC=PO3S?G!#cC'?G!#cC5Q!#cC$TQ=l!$+]/>i!#ei+~!'+i$?H!#c:1!#H\&!sC$I!uM9i!#a}4?J!#a}~Q!#^6~!#^6~!#^6~!#^6~!#^6U!#8[F!'HE&S?!'m[A;<Q!$/u2!s$7!#^`z!#^V->sQ>tQ!#]b1>w!#]Y/!|;$L!#]T~!#]T3Q!#\Vv?IQ?J!#SFf!,w@D?I!#\V6>i!#Nq'!$M`~!$M`~!$M`~!$M`l?K!|Xf!$M3X!'QfsQ!$LJr!#cg~!#cg~!#cg~!#cg%!#JhFzQ4j!$@^2!#7Yz!#dD8y!#C/+!#dA~!#dA_!#aj/f!#aj2fQ!#a];?2!#aE$?M!#`P+?2!#aE%NO2S?O!#CU$!sG2!v1+!#aB$PQ73Q?MQ?O!sO3!#a,$Q!#a,$?MO!#a,KNQ?Q!#a,b?2Q?2!#a,%?2!#a,'!#`B0P!#`B~!s%$!#]q,!#\bx?<!#\TZ<!|m$!#WH4!#R`\!s+$!#RXN?C!#RO0C!ys1Q!#PFZQ!#OK~!#OK1!$3}-?F!#CU+>!#CU%R!#M/,!#Lw9?F!$14+W!uy-!$3u?R!#OX6S!#OX=SO3S?S!#OX+S!#OX5T!#OX$WQ=k!#OX/?H!#OX-65O2S?T!#OX1W!s>&U!uZ9H!#OS5V!#OS~!#OS~!#OS~!#OS~!#OS~!#OSy!']|'S?W!#OSAD!#OS~!#OSd?L!#OS-!|;%X!#OS~!#OS~!#OS,UQ?V!#OS`6w!xX$C!#OSCU!#OS6?H!#OS~!#OS~!#OS~!#OSvW!|Xf!#OSXA!#OS~!#OS~!#OS~!#OS~!#OS~!#OS5;<!#OS~!#OSF!$4t%WO2!#O[~!#O[u!$Oe%WO2S?Y!#Of1?YQ!$2E>>}!s^&Z!#Oq%[!#O#,Z!#Oq%\O2S?]!#F?%!sG1!#Oq1^Q73Q?[Q?]!sO3!#Oq$_!#Oq%[O!#OqK\Q?_!#OqcZQ?Z!#Oq&Z!#Oq9^!#Oq~!#Oq~!#Oq+!$+l'6wO3S?`!#P#Z`!#P#~!#P#H!#{D%!zZ$!$]80?a!#P2~!#P2~!#P2&R!#P2-!#D4$b!#P2-!#MV9R!#P2'65!+/2$!#P,?U!#P,6V!#P,=VO3S?c!#P,+c!#P,5W!#P,$ZQ=j!#P,0T!#P,-1UO2S?d!#P,0!%R>$2S?e!uU9T!#P,5f!#P,~!#P,~!#P,~!#P,~!#P,~!#P,z!'uN&S?g!#P,AQ!#P,~!#P,eX!#P,-!|;%h!#P,~!#P,~!#P,,eQ?f!#P,`;C!x$$h!#P,Ce!#P,7T!#P,~!#P,~!#P,~!#P,vg!|Xf!#P,XI!#P,~!#P,~!#P,~!#P,~!#P,~!#P,6D!#P,~!#P,L65!#P,~!#P,}!#E>$i!#P,2i!#P,B!s^%j!#P,%k!#O;,j!#P,%lO2S?m!#F:%!sG1!#P,1nQ73Q?kQ?m!sO3!#P,$o!#P,%kO!#P,KlQ?o!#P,cjQ?j!#P,&j!#P,9n!#P,~!#P,~!#P,5;CO3S?p!#P,Zp!#P,~!#P,N!zZ%q!#P,0q!#P,~!#P,~!#P,&b!#P,-!#D4$r!#P,-!#MV9b!#y9+U!+F\$!#P,?X!#P,6Y!#P,=YO3S?s!#P,+s!#P,5Z!#P,$]Q=i!#P,0d!#P,-3[O2S?t!#y41U!s>&u!uU9d!#P,5v!#P,~!#P,~!#P,~!#P,~!#P,~!#P,z!+'%&S?w!#K'AX!#P,~!#P,eh!#P,-!|;%x!#P,~!#P,~!#P,,uQ?v!#P,`8hQ7EQ!/gfD?u!#P,7d!#P,~!#P,~!#P,~!#P,vw!|Xf!#P,XV!#P,~!#P,~!#P,~!#P,~!#P,~!#P,6Q!#y4~!#y4MU!#P,~!#P,}!#E>$y!#P,2y!#y4C!s^$z!#P,%{!#O;,z!#P,%!s'$}!#F:%!sG1!#P,1~Q73Q?{Q?}!sO3?4O2S@0!#P,%{O!#P,K|Q@0!#P,czQ?z!#P,&z!#P,9~!#P,~!#P,~!#P,58hO3S@1!#P,Y@1!#y4~!#y4OUO2S@2!#P,/@2!#P,~!#P,~!#P,&r!#P,-3[O2S@3!#P,-!#MV9r!#P,'3[!%FV$!#P,?[!#P,6\!#P,=\O3S@4!#P,'@4!#P,5]!#P,$`Q=h!#P,0t!#P,/fO2S@5!#P,0!/yt&@6!uU9t!#P,4@7!#P,~!#P,~!#P,~!#P,~!#P,~!#P,z!+B^&S@!-[@A;_!#P,~!#P,ex!#P,/!|;$9!#P,~!#P,~!#P,+@6Q@7!$rhakQ7E!0+wE@6!#P,7t!#P,~!#P,~!#P,~!#P,u@!|Xg!#P,X]!#P,~!#P,~!#P,~!#P,~!#P,~!#P,6X!#P,~!#P,L3[!#P,~!#P,}!#E>$:!#P,1@:!#P,B!s^%;!#P,$@<!#O;+@;!#P,$@=O2S@!/Q5%!sG2!#P,0@?Q73Q@<Q@>!sO3!#P,$@!#P,$@<O!#P,J@=Q@@!#P,b@;Q@;!#P,%@;!#P,8@?!#P,~!#P,~!#P,54kO3S@A!#P,ZA!#P,~!#P,N!zZ%!%Fp0@B!#P,~!#P,~!#P,%@3!#P,/fO2S@C!#Ma,!#MV9@3!#P,+f!+kl$!#P,?^!#P,6_!#P,=_O3S@D!#P,+D!#P,5`!#P,$cQ=g!#P,/@5!#P,-4?O2S@E!#P,1f!s>&F!uU95!#P,5G!#P,~!#P,~!#P,~!#P,~!#P,~!#P,z!+Z;&S@H!#P,Af!#P,~!#P,d@9!#P,-!|;%I!#P,~!#P,~!#P,,FQ@G!#P,`3yQ7EQ4A!#P,CF!#P,6@5!#P,~!#P,~!#P,~!#P,vH!|Xf!#P,Xd!#P,~!#P,~!#P,~!#P,~!#P,~!#P,6_!#P,~!#P,Mf!#P,~!#P,~fO2S@J!#P,2J!#P,C!s^$K!#P,%L!#O;,K!#P,%MO2S@N!#F:%!sG1!#P,1OQ73Q@LQ@N!sO3!#P,$P!#P,%LO!#P,KMQ@P!#P,cKQ@K!#P,&K!#P,9O!#P,~!#P,~!#P,53yO3S@Q!#P,ZQ!#P,~!#P,O!zZ$R!#P,0R!#P,~!#P,~!#P,&C!#P,-!#D4$S!#P,-!#MV9C!#P,'4?!'S/$!#P,?a!#P,6b!#P,=bO3S@T!#P,+T!#P,5c!#P,$f!'^j%!uJ,EO2Q>!#Or+!1L@&@!$u^8@E!#Or5!%D6~!%D6~!%D6~!%D6~!%D6~!%D6{!+q]&S@WQ>8!#OH~!#OHXI!#OH-!'7_/!#F:M!#?N]!#OEvUQ@!%Caa4AQ!&llG@!%Ca7@E!#OE~!#OE~!#OE~!#OEv!%Ca~!%Ca@k!#OE~!#OE~!#OE~!#OE~!#OE~!#OE6f!#OE~!#OEL4?!#OE~!#OE}!#DV$X!#OE2X!#OEB!s^%Y!#OE%Z!#NS,!%DD$S@[O2S@\!#ER%!sG1!#OE1]Q73Q@ZQ@\!sO3!#OE$^!#OE%ZO!#OEK[Q@^!#OEcYQ@Y!#OE&Y!#OE9]!#xL~!#xL~!#xL6AO3S@_!#OEZ_!#OE~!#OEN!zZ%`!#OE0`!#OE~!#OE~!#OE&SO2Q>A!|^&!#Ln9S!$rG+!,?h$!#O2@d!#O26e!#O2=eO3S@a!#O2+a!#O25fe!+#u5!s$'g03Bb!t&/!'zA$!t,$O2S@bQ=FQ2@Q@bQ=H!s/'J!s/'M!s/'P!s/'S!s/'V!s/'Y!s/'\!s/'_!s/'b!s/'eQ2EQ@b!&UT<S@cO4S@deQ@dg03D!1]V$Q1mg03ECS@eQ2Y!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%X6;O1S@!0xt$!s$~!s$~!s$~!s$~!s$~!s$_S@gQ2@Q!,S1%!s/$2G!s/~!s/~!s/PEQ2>O!,C}YS@!+0s$?Q<7O1Q7OQ<7Q5X!'/z$!s<2^!s<8c!s<8e!s<76<O2Q2E!s<'!u&/S@iQ<9Q=@Q@cp+03oQ!+2zalO!+2zAlO!+2z3!sZ&!+2z8S@jQ51!+2{$Q24!1sX%mQ26g03FSQ5SQ28O1S@kQ2@!uz$8!#[,$!s4,!&tW&!s9&<3!sB,3^!sP/3_!s40`!s40a!s40d!s4,W!s/'\!s/%g03GbS@lQ6<Q1JQ4[O1S@mO2S@n!sP'e!s/&6M!s/'P!s/'O!t3,5>!tA/5?!s40@!s4,R!s=-B!sK0C!s40D!s40E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s40NO!x`$!zN$3!s$aQ2@g03I0S@og03J<S@p!+2F%!xh&Q@n!,Cz$@oQ@p!1Xw,hQ5cQ5SQ1hO1O2!sJ0iQ3f!sf,!x:$4X!sJ2!sn16L!si5[!si21h!siAG!si41U!si+6<!sa?B!sa465!tL/5^Q@m!tL@5T!tL5W!si2!uzC6!si5!#NG$!sn2!v#B5X!sn5Z!si+5^!sa?n!sa%EQ@o!&x@E@qQ@fQ!+Di$!+F^'!+FM'!+F<'!+F''!+Er'!+Ea'!+EP'=>Q!+EY12ZQ<T!tz%!s=0!u>&!sB8^!s=83!s=:_!s=9`!s=9a!s=9d!s=9e!s=84l!s=859!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=%!+M\4!s$c!t8$EQ5u!s/'y!s/'v!s/&=L!s/'O!s/'R!s/'U!s/'X!s/'[!s/'^!s/'a!s/'dQ2EQ=E!~x7S@r!t],!#WN$=EO2S@sQ!+Dq$!th%5u!v9%!s=3v!s=6u!s=&EQ@s!tA'Q@r!t/&!s%%<7Q1TO2S@tQ3iO2S@uQ<7O2S@vQ47Q!s4$!s/$tQ3iQ47!sV%!1dg$O4!'t[$!#8h'!sYAW!sY-5e!sYK`!sY+c!sYH\Q4c!sY+^!t4K]O4Q3_O4Q5X!vO&v!wj09S@wQ;oQ3kQ44g03KHS@xQ3o!,eQ$2S@y!t#$!s9+Q!sU$O4S@zO2Q1GQ@yg03LWQ1mQ@eQ@gQ3~Q@hQ@ig03M^Q24!#G-%!'b?$@jO2Q@cO5Q!,f\&8Q@zO3dQ40g03O0S@{Q16f0O1Q1!2nv$1!,^J$6f2O1f1f0!-[6'4;f3f2O2!s/%1O2O3S@|!#bo$!sI,!%,u$!s/$0O2!sc&6f3O1!sA$!,w[%S@}Q@|!sB&4O1!t$$!0>M'3ON!2Vj%3f0n20!#`<&12!s-%0i2Z2b!#b[$Zi2[2b!,yz$[!s+$<S@~Q!uM4@}pB112Z!s+$[!s+$<SA0f0Q1<Q25Q1OQ24O1SA!0^}'4!w7%!uM$!sK%!uO$Q1<QA!ut$dO4i2\1!#dY$\f4f3!u+&L!2>V,Xg03P2SA2!+Wb$40!+Wbhm!#KfBm!s6,b!sZ1!+WbFA3g03Q=Q@wO1SA4!xt%XQ2=!#fA%!5rr$3RGg03SUQ<9g03TcO2QA4O2O2Q2GO3SA5Q!,jI&!y,%SA6!,jU$4!'&<$!2@//!vI%UlSA7!#eB%nQA3Q@wO4!2B0340!#MV%n!2B0%!s@%f0Q!,fn$!u5$W6!u5&8O2O1g03X>SA9QA3!s_$g03YK!sG&:O3!sn$!#h@$!#iL%2O!2G\-XQ!x0+1!x0in!x0Cn!x05n!x0N;Q!w~0!wS+!wJ+3!wJ8Q!wE+oQA;!wE:!4-&%3o!wE:;Q!w;%QA9QA;!ss&!w+9!2GiH4!3+x%4!3+x$SA<!2GlY4!3+{'4!3+{B45!zr%=O!2GoI!y=13!y=h!tt$!y=?40!y=4!sZ'!y=H>!y==!up3!y4/41QA>!y4/A<!xu5>!xu/>!s\&!xu3!vS04!vSi1!vSC1!vS51!vSN?QA4f1!vS5!yQ+6!|jA42QA?!|j:!#[a%42!|j11!vs'?!vs/?!ss&!vs1!|bJ!31>%4!31>$SA@!|b[!31A'4!31AB49!|b%A!|bJ!y/+6!y/`7w!x{?3!s6+;K!xoHQA4f3!xl51Hf!xf$Q!uU3!xi05!uH&7!{Qi4!{QC4!{Q54!{QNB!~C0@!zN+4!zN'B!zN/B!uX%!zN4!vG47!$$w$!y&$:!|;B6!vP&8!vP`8A!vD?5!xr,P!v8JC!}w:8!|e&6!}w15!vO'C!vO/C!sP%!vO0!}uJ!35v%4!35v$SAD!}u[!35y'4!35yB4!35yKf0!x`39!x`-<!x`B9!x`&;!|2i8!|2C8!|258!|2NE!|20D!xa+8!xa'E!xa/!w:$9!xa3!ut-:!ut&<!uti9!utC9!ut59!utNF!{n:<!z^&:!{n19!v3'F!v3/F!sP%!v3-!{lJ!38n%4!38n$SAG!{l[!38q'4!38qB4A!{lN!xD+<!xD&>!xDi;!xDC;!xD5;!xDL!{70G!x&+<Q!-8o,4?!u@i<!u@C<!u@5<!z^NH!y~/!#4t$!y~0!yi4@!yi&>!yi&I!uv+=Q1O!#wM$AJg03ZTSAKQ!s%O!s}%>Eg03[\SALQ3eQ1g!u^&=!'p;-!#Y2$O!$H<%!'mU04=O1O2SAM!+2r%QAL!#kS'!vu+!-0f$AN!so$>EQ!t;7W!t60AM!tM-!s{/g03\YSAOQAN!1t:&hO2SAP!se&!t+9!/Ox$!t+0W!t|3!sz%!,GH$!tu=U!so3!&1E$!so5!tk%@mO2SAQ!sz@!-|g$!tk0U!vi4b!vi1R!sv?f!sv3!%9'$!tr3RQ!vTB!-[T$!so0f!so9!vTCh!so3!$AR$!t`6!vI'!{w%SAS!$J3'!~`&!{h2!~`+@!~``AN!~T?=!sN,!,ALIATQ@k!~H+T!|z%@q!~H>!4IP%4!4IP$SAU!u^+>QAJQ!~;V?!wT6>!~63SAV!~9<>!~9%W!+b;$AX!~<:>!zQ%YO2SAZ!xr8>!~?+SA[!xu,!'4}/SA\!x}3Y!z_&SA]!s}<!~8%SA^!s}0!~;$SA_!sx5!zh%SA`!tw=!+2w$Aa!sx/!~D%SAb!tr6!zq$SAc!sx<!~?%SAd!tr0!~B$SAe!~E8!vr&fO2SAg!t#=!~H$SAh!t#/!~K%SAi!ty3f!vm+j!sx<!~Q%SAk!sx0!~T$SAl!sx5!vm'm!vm=!~Z$SAn!sx/!~]%SAo!tr6!vm&p!|:+!#@j$ef0O1QAS!2{w%AX!}d$!|T3B!|T&@!#Co0?!|QZ@!uK6?!#;a5!tj%!|&6?!x6%q!#5s9?!#;@4!}=5?!}=%r!#;X9!vV$q!#7r>?!#;H5r!#;H9q!#7r>?!#;H5r!#;H9qQ!#;==?!#;=5r!#;=>!vf&s!sv?!#;=1r!#;=9s!vIC!#;=2r!#;=9s!vID!#;=1r!#;=9s!#;=2pB!3's%AWQ:`QAWO1O6!#;G&!#8g_VQ1O!sv$Q!#7Q'[O3QA\Q!#6b'^O3QA_Q!#5x'aO3QAbQ!#56'dO3QAeQ!#4E'hO3QAiQ!#3['kO3QAlQ!~q+nO3QAoQ!~/-Q@~Q!#uE'9QAJ!#u=&8!#u=29!#u=+JO!#u=$!#u8$!#Tz&I!sM$8!6u8&<!sj$!tp$JO!/^+$=QAJQ1=!#314!5\z%4!5\z$SAt!vv+Af0!vuRK!so%!xu5A!#33-SAu!x}-!~D2A!sH%v!#3O9A!{g%wO2O3SAx!t9;WO2SAy!z3/!+F;-Az!z;5w!{u$SA{!t$%|!t$:65O2SA}!t$2!t=$~!s{74YO2SB0!s{$B1!t};UO2SB!|20!'A2%B3!tx8QO2SB4!s{%5!s{:3[O2SB6!tx2!t8$7!#3d9!v{%B8!t#%9!t#;fO2SB:!t#1!t<%;!t|4B8!vv%B<!s{%=!s{:4?O2SB>!s{2!t8$?!s{7!vv%@!s{%A!vv;hO2SBB!s{1!t8%C!tx8!vv$D!s{%E!#43-Uf1Q29f0!#4,'!|O-!3e1%4A!#<Z0@!~2$!|MU!uC7@O!#Q=8!|J2@!{D$BF!|J:@!xM%GO!#7Q8@!#<s4BF!#<[=BG!#98>@!#<[4BF!#<[8BG!#98>@!#<[4BF!#<[8BG!#<[>@!#<[4BF!#<[>!vN&H!sv?f!sv3!#<[7BH!vIC!#<[1BF!#<[8BH!vIDh!so3!#<[7BH!#<[2g03]6SBI!#`pFF!{Y&D!{Y&!#`mXE!#`m'C!#`mBH!#`mHfAQBI!u->!4ps%4C!}a1BQ!6}4'!u?X!4q+'4!4q+'!6}2:BO5!uX01HfD!#kL,!4qKAQBEQ;q!#A8&!#=@,Q29Q!#4`'!u8VC!sd$!u9$AO1O<SBJ!u<?AO5SBK!wq1J!u9&!5sq5SBLO2SBMO2f0Q;qQBJQBMg03]PSB!3_lX!u&&Ag03^gSBOQ!s%4!uA$QAwO2SBPQA{O2SBQQB0O2SBRQB4O2SBSQB8O2SBTQB<O2SBUQB@O2SBVQBBQ4aQBCQBD!s%$!tt`=QBUQB>!sx$?QB@!s%$!sx`9QBTQB:!sx$;QB<!s%$!sx`5QBSQB6!sx$7QB8!s%$!sx`1QBRQB2!sx$3QB4!s%$!sx_A|QBQQA}Q4aQA~QB0!s%$!sx`xQBPQAy!sx$zQA{QA{!sx`!~a$!z8&u!s|$vQAwQAwp!#SK$\!#IX%AuO!'q-&Av!,eg6!#Bi$O2SBWO1SB!$|k&2mQBW!s>%Y!%'q-g03`FSB!-r<+4D!#:Z$[!#B\%!2h3&B[O!%B_$Z!s?&]!s4'O!sb,FO1O1!#:O%!}}+000SB^QB!-u5+4E!t2%_!#An%`!t2'_!t2,!s?$a!t2-!sb'G!t2%Q!t25b!t20!tZ$SBc!#Cw%d!t2'cO2Q7k!t#6H!t#$!#;k$!t#1e!%/76?!#jY'BfQ7@Q7\Q1^!v='!sf1g!2fl0h!2Zy3Bh!sH&B]!#5T,=SBi!%0G/!uU/N!uU%j!wT&!uG'BjO2Q!wb0!sW'P!wb<l!%1H:!u[&@mO2SB!2iQ,@mO2!uc'Q!st3!2iQ0@m!uc5!2iQ&Ba!uc1pQ!zF/U!uW%!#XT$SB!,mp&BqO2Q!y/0!sW'W!y/<s!t#0V!t#%t!y/&u!t#'t!y/3!sW'X!y/<!,\y$!,/mV!%4>@!2;1$fQ!%3g$8hO3SB!+6j&SBx!%@6C8!%OxB!2_=H!tB+!%?9$!%4qF!v/&1Y!,/+$!|-%yQ8}O2SBzQ8?Q1XQ9U!,-q$96O!%O$4!%4:'f0!+q`3XO1!{b$p+04OO4SB{!tP$!%48d!0/>%i2]!2_3&!2n&$]i2^!s8&1!%MW$^i2_!s8'!v&%_i2`!s8'!,H%$`i2a!s8'!,0w$ai2b!s8'!#Yw$bi2c!s8'!vl%ci2d!s8'!vx%d!s+$!%@I&!,8[%J!#Vp&O2OHQ>\!,-7%A!2q4+!#IM+B!#NW%!wS&!#Wm'B|!#^a&QBXQ!#8`0QB\QB^QB`QBbQBdQ!#5T7BfQBgQBhQ!#4P2kQ!#3U=BmQBnQBoQBpQBrQBsQBuQ!|S%!,Dr=!%=QE7tQ6wO3Q6x!s7&!s=+4jO3SB}!s-&~!%S-A!{0%!vg/f0!v_'QB|!v`-C!2u6'f0!z[,O1SC!s}%!zQl!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!/Up$c!s+$!yI11fQBPO1SC2g03a7SC3p!#F[+C4O6!yS:!#Uv3B!uk%5!ux,!sK/f0O2SC6!yj~!yjX!#7?@!ym@:z!yb,7t!s/&9^!y]%C7!1$K,!#5iL!v|,f0f!vm$8!vm0f0!,Tp$!y{-9!#L~%!#5j/!z''!wE+O2SC!/PPj!z4gC2Q!yr5!0@L,k!#QM'4SC;!yD~!yDn!#<X9!#<zf!%etEB}!%KSGB}!#=L`!#=7'!#A:$!26r$!zL,!%S#%C<!#=OAQ!#=,r!s+$!zLc!#<,+{!#<,51gQC!uc0=Q!#<=865O2SC>Q!#<1,!#6B4C>QC0!#<Q~!#<Q~!#<Q;;C!#<Q-B~!#5d%?!#<CV!'OQ$gQC!#?}-C@!#5D&Q!#<5~!#<5S!yY'1fQBQO1SCAQC3Q!#[c&CB!#5B'!yL2C!'ma$SCCQ!#;d,!yE6C!#<a/B|O2SCD!#<=~!#<=~!#<=5;<!#<=5C7!yW&E!#<=_C8!#Fa-gQC9!yh/F!#<02Q!#;q~!#;q[CAQ!y]1C;!#<,2!#Q\%!-U;%B|!#<61G!#<6~!#<6~!#<6~!#<63~!#<6H~!#<6qQC<!zS/H!#<7%H!#<7~!#<7{!zj'!#<?'B0!#<?9A!uk/IQ!#<?81UO2SCJ!#<?4!#6K-CJ!#<?-!#6@5JQ!#93$!#<_~!#<_~!#<_78h!#<_-C?!#6-%K!#Q|WU!#<_%@!w[/L!#<_~!#<_d!z%'1fQBRO1SCMQC3Q!#qD&CN!#60+!yt1C5!#C-%O!#<g4!ym0OQ!#<V,!ym6!$%b0C!tD$P!#=/~!#=/~!#=/6D!#=/6E!z#&Q!#=/b!#Cl%!#=/%!$+A,SCR!#=/~!#=/tCMQ!z,1!#=7'C=QCG!#=C8C!-j5%C!#RS2S!#=C~!#=C~!#=C~!#=C2C!,>3HC?!#=CsH!zg/T!x2&T!#=C~!#=C~!z~0!#=K+4!#=K9!$a-,SCU!~00!#=K+3[O2SCV!#=K5!#7/,CV!#=K4!#6|/V!#=K-!#6|5VQ!#:?$!#=k~!#=k~!#=k74k!#=k/K!#6j%W!#=kV!'%i$gQCL!w{/X!#=k~!#=kl!zQ'1fQBSO1SCYQC3Q!$01&CZ!#6l+!zD1C!+@:%C[!#=s5!z=/[!#=s4!z=0[Q!#=b,!z=6[!#>;0@O2SC\!#>;~!#>;~!#>;6Q!#>;6!&Vb$SC]!#TDcU!#>;-!0wt-C^!#>;~!#>;|CYQ!zU1!#>C+I!#>C+C=QCS!#>O9@!#9C%@!#>O1_!#>O~!#>O~!#>O~!#>O3K!#>OHK!#>Os!0~t-C!3t9%C`!#>O~!#>O~!#>O/!{:'!#>W+8!#>W9!0qD-Ca!~L0!#>W,fO2SCb!#>W5!#7k,Cb!#>W5I!sF1@!#7`>b!#>W-!#7`5bQ!#;K$!#>w~!#>w~!#>w73y!#>w/W!#7N%c!#>wWf!#>w%X!xC/d!#>w~!#>wt!zy'1fQBTO1SCeQC3Q!$H&&Cf!#7P+!zl1C5!#F>%g!#?#5!ze/g!#?#5I!sF1P!ze?gQ!#>n,!ze6!$&H0CLO2SCh!#?G~!#?G~!#?G6X!#?G6]!zw&i!#?Gb!#F|%!#?G%^!{0/j!#?G~!#?G~!#?G$CeQ!z}1!#?O+U!#?O,I!#?O+C=QC_!#?[9L!#:O%L!#?[1k!#?[~!#?[~!#?[~!#?[3W!#?[HW!#?[s!0uR-C!4iz%Cl!#?[~!#?[~!#?[7!{N'!#?c+<!#?c9e!v'/m!~h0!#?c+4?O2SCn!#?c5!#8O,Cn!#?c5U!sF1@!#8D>n!#?c4!#8D/n!#?c-!#8D5nQ!#<W$!#@'~!#@'~!#@'74A!#@'/c!#82%o!#@'V!&aA$gQCd!xc/p!#@'~!#@'|!{I'1fQBUO1SCqQC3Q!$a/&Cr!#84+!{<1C5!#Gr%s!#@35!{5/s!#@35U!sF1P!{5?s!#@34!{50sQ!#?z,!{56s!#@S0XO2SCt!#@S~!#@S~!#@S6_!#@S6i!{G&u!#@Scf!#@S-!+Z4,SCv!#@S~!#@S~!#@S0CqQ!{M1!#@[+a!#@[,U!#@[,I!#@[+C=QCk!z61!#@g'!4H'%CX!#@g1w!#@g~!#@g~!#@g~!#@g3c!#@gHc!#@gsl!{K/x!x2&x!#@g~!#@g~!#@g?!{b'!#@o+@!#@o9!+^X,SCyQ1!#@o71hO2SCz!#@o5!#93,Cz!#@o5a!sF1@!#9$>z!#@o5I!sF1X!#9$>z!#@o-!#9$5zQ!#=c$!#A7~!#A7~!#A7/{!#A+,o!&qv-!#A%JBy!xn$p!xn,!#@w~!#@w~!#@w$!{Y'1fQBVO1SC{QC3Q!${$&C|!#8X+!{L1C5!#I6%}!#A#5!{E/}!#A#5a!sF1P!{E?}!#A#5I!sF1h!{E?}Q!#@n,!{E6}!#AG0d!x?%!#AD~!#AD~!#AD2f!#AD6u!{_%!#AAa!#In%!#AA%!%A,,!#A>~!#A>~!#A>8C{Q!{l1!#AF+m!#AF,a!#AF,U!#AF,I!#AF+C=QCw!zA1!#AR'!4a4%Cd!#AR/!#AO~!#AO~!#AO~!#AO3o!#AOHo!#AOsx!#>B-!/|&%C~!#AO~!#AO~!#AOG!{s'!#AW+D!#AW+!%8YVBOQBVQBDO2O<eQBJeQ;qQBKQBLg03b`!%8d7p+04DfAQ2Fp+04?f9Q40O:!%8s$f;f1g03d5f1Q2FQ2FQ40f0O5O2i2e2Hr!xB$e!s+$0!''++i2f3Hms!v3$!5}J$\!s2%i2g4__r!vY%g!s]$fi2h4Hinv!s4$h!/1J$n211100001012!s/$0!%%6$\i2i3Hf!tF%i!sSEj2H!'2&$j!sRC!s+$!5|D%n20!sL-123000i2k1e!u-$ki2l4Hsok!s4$li2m3Hf!y&%mi2n3Hv!s3%ni2o5Hpin!v#%oi2p4Hsc!|-%pi2q4Hsc!${]$qi2r3A5!|=%ri2s3A!$zc%si2t3A!${&%ti2u3Z!s@&ui2v3Z9!s3%vi2w3C!s@&wi2x3C4!t%%xi2y3C4!|-%y!s+%i2z4Wlb!tf%zi2{3P18!uw${i2|2P!'2d$|!v'+0!v};}2P!#6Y$}!vW7!sR1~2P!t2%~!sR?212\i302U!}?$30i314UPB!vS$31i324UST!uC$32i333US!s3%3i343FR!~5$34i353Pz!z9$35i363Pz!}q$36i373Pin!s3$7i385Pstrm!s5$8i392PS!s2$9i3:3MO!s?%:i3;1T!s1$;i3<3MZ!s>%<!s9'=3_H!vR$3=i3>3HG!z2$3>i3?3_H!ul$3?!v@D3@3_H7!sS$@!sSEA3_H6!sS$A!sSEB3_H5!sS$B!sSC!xcD3C3_H4!ss$C!sSED3_H3!sS$D!sSEE3_H!yf$3E!sSEF3_H1!sS$F!uwEG3_H!s3$3G!sSEH2_H!sR$H!zhEI3Hfl!xv$Ii3J3HIN!s`$Ji3K4HOUT!s4$K!uDEL5H!zG%013L!tqEM3HPB!sS$M!sSEN3HHD!sS$N!sSEO3HPV!sS$O!sSEP2HW!sR$P!sREQ2HS!sR$Q!sRER3Hsp!sS$R!sS=i3S2RF!wB$Si3T2Ch!s2$Ti3U2Cp!s2$Ui3V2Cw!s2$Vi3W3Hol!s}$Wi3X3Hao!s3$X!weEY4Eout!sT$Y!sTEZ3Ein!sS$Z!ubE[2Lh!sR$[!sRE\2L!v5%\!sRE]2Lw!sR$]!{+E^2HC!sR$^!s+$Di3_2MF!s2$_!t8C!sL$E!sLH!}_F`3HR!tY%`!sSC!wNC!sl$G!sLHH!xBEa2Zs!sR$a!sxHT!v/HU!sLHV!x/C!v{%i3b2MP!s2$b!w/Ec2M!}E%c!tRH!#65Ed3Hpb!sS$d!syHH!syEe3Har!sS$e!sSEf3Hsc!sS$f!sS'1!{X<g4El!5;2$3gi3h3Eh!s3%h!xxEi3Ew!sS%i!sS=i3j3HS!#;@$ji3k3HRZ!s3$k!t/El2H!#8&$l!u>+0!u>;m3Hp!#?G$mi3n3Hp!sl$3ni3o3Hti!s3$oi3p3Had!s3$pi3q2H!~x%qi3r3Hf!#=c$ri3s3P1!#<A$si3t3P1!ss%ti3u3HRG!s3$ui3v3HDI!s3$vi3w1X!s1$!sx$2;i3x2m!sj%xi3y4reg!vJ%yo").
Qed.

(* ===== +0x1220 with wrap 2: wrap := -2, then the return value ===== *)

Lemma t38_blk2 : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> ds_wrap X = 2 -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x11f4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DI m1 M (Defl6_6_free.t2_st X)
    /\ getr R 2 = zw SP /\ getr R 12 = zw (if ds_pending X =? 0 then 1 else 0)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hw Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48. sc_cell Hsc ds6u_pending C40.
  unfold Defl6_6_free.t2_st. rewrite Hw in C48 |- *. cbn [Z.ltb Z.compare Z.opp].
  apartF 1%nat 6%nat A16.
  destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    run_gen_open HPINS 16%nat [false] [RVal (ELit 2); RVal (ELit 0)] NoBounds (@nil Z). 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap' m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_gen_open HPINS 16%nat [false] [RVal (ELit 2); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X]. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      pose proof (DI_st_wrap' m1 M1 X v (-2) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
    ex2. split; [exact Hms|]. split; [exact HDI2|]. split; [reg1 HR Hfr|].
    split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
Qed.

(* ===== the FINISH test at wrap 2 / -2 without the gzip trailer: +0x1018 -> +0x1020 (flush <> 4) or +0x11f4 (wrap -2,
   flush 4) ===== *)

Lemma t30_blkn : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  (ds_wrap X = 2 \/ ds_wrap X = -2) -> (flush = 4 -> ds_wrap X = -2) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R (Defl6u_4.t30_pc flush X) m s6u_rom)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hw Hf4. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48.
  unfold Defl6u_4.t30_pc.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb].
  - rewrite (Hf4 Ef) in C48 |- *. cbn [Z.leb Z.compare].
    assert (RD48 : exists bs, rdn s6u_segs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967294)
      by exact (cell_read_at s6u_segs m (S + 48) 4 _ _ C48 eq_refl).
    run_gen_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 8%nat
      [true; true] [RVal (ELit 4294967294)] NoBounds (@nil Z). 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run_gen_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 4%nat
      [false] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 1: ob_sc_b.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
