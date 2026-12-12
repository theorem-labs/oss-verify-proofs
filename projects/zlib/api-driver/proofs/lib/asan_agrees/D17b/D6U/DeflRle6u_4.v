(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the tail blocks.
   need_more (+0x494), the break (+0x49c: insert := 0, FLUSH_BLOCK(s, 1) for Z_FINISH), the sym_next test (+0x4e8),
   the returns from flush_pending in the tail (+0x564, +0x5b8), and the prologue / epilogue (frame 128: ra, s0 .. s11,
   the two locals). Same kit and style as DeflHuff6u_2 / DeflSlow6u_7. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_5 DeflRle6u_M DeflRle6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DeflRle6u_4 () := KReplay.lz_vm "#$nEC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tLD!ua>1Z!uZ/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC:!sjT4D17b3D6U9DeflKit6u7DI_init!st_;DeflRle6u_M<DRLE_FRAME6u!s{k9!s{&!sxa!uk,2DI!ys83and00!wcY7BitsLib2BR!ts_6Segs6u8s6u_segs!ugjFdC56Stdlib6ZArith6BinInt1Z3mul!t4V8ZlibSpec6zmodel<DeflateState>ds_lit_bufsize!u;jRZ!tvs9ds_window!t$s7ds_prev!s~whead!s~wstrmI!#5M>0!wFx_!y9Z!t$@<ds_hash!t'$!#9@9x!#9Z39Datatypes6option00I!#9bT6CatSim6msteps!#:Mamkst!#3We7s6u_romC<!#79g43FXG4Walk3FRM!#86i13LOC!srk5HREGS!xN<4bool!#8:Z9!#<w$Tac6reg_inK!t5<list!#>m3!sF31K!tuA2!tuY6MemRel9!s7$_out!v+=prod00K!sFA1!#9:<sub!#;}`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!#4Je9TreeM!s0$tree_len!toc9dsl_pendA!y4`6mapped!t[b8dsl_SIZE!snb=p!uI$ing_bufC!#C'7notK!#7]B!|@a5cell!wfc8p!#?A%!t{<3na!~z?!sE$1!z;f6ZIface7arr_len!sxrge!}lc6p!#Aa$!sldhea!{/[Z!#3H&z!#3Hk6p_strm!t_b9zsl_inpu!#>D_<DeflBlkApi6u:zsl_outA!#Mfj6RZmisc!ssi3CST!ual5rod!u\k3GDo!#4@75proj1!t3_:TreesRod6uAtrees_rod_clear!u4a!v'0;got6u!s}%!u?=2!~~m3arr!#IOr8cs!{u&!#?s;ad!#RL<6of_natC!#97;length!u+s:cs_out_!#Oxu<cs_avai!~1$!un<2le!#]h?1!y#86eq_ind!|Ni<region_facts!x+=pow!u<>t!#6Ma6zp!#E>]!sl'5zp_in!skZ!~J'@!#BX$!~I$apart!#3Hi3!#^fa!sq-9trod_ok6u!#SI7!#cw$0I4!wu&9micromega:ZM!s1';!x2%!tS$!#Sw=!#Lx$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#RR=!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#l%72eq!#T4C1!t:A=!t:0C!zh<4find!v^E!w%F7!#]n8or!#W~Z!#4I'5tr_lo!skfhi!skb8tr_sdesc!snV3D6S@DeflSlow6_1_free6wf_lbs!#3n?3!sD@!|UF5!t|e2!t|$4hide!ssk6hidd!#OfW!#=d59dsh_flush!#Evk6zrh_S8!#CB<modulo!t>r1!svl9zrh_strm!syv8!syl7zrh_PB!trm5zrh_W!#i[^9u64_range!#|&@;bv_unsigne!#Eji8apart_ij!#7V5;ZifyClasses;rew_iff_rev!#GP2Peano2lt!siB5mkrelI!#[4?0!{b34Znat5Nat2Z6inj_lt!#=7H5!#6uX:FillWinMem5!#Ei$!t}+5Lists7ListDef3nth!#4E^!yR&_free:zr_!#J9$sK!t=:6Forall02I!uMX6!#kv$8sideco!#}z\!sn+c_deno!#JdY!#mT+3mkE!#Q@;3app!t/c6NoVa!#cPW!#<&73dfF!#Qur?ds_dyn_ltree_fc!t-{d!t-'!wzcF0'K!zDi1K!$6|?5Instr;branch_!sX$2!tHY!$2W,4expr0;!snj!t^k1C!snc2ed!#3CB1!~S`9scs!~Ti=!t^%_of_rev!#KU73and!#Z198!#Z1$_rC3!#;q$7tactics<f_equal_help!#8tH!#FHE4!xPj3!vTc7pins_okI!t^i0!z0evv!uJc8vb_goal!#yXf;LmatchModel8wb!#B,%!s~rp!s~'!v[c3vf1!v\df!v\'!yqcrg!so$!#?C_6!#@Q$00K!slg!#4Z`7flat_ok!#?B<snd!t0`6sok!t/@fst!$Jz:?!s<2>Riscv!sE+8store_ok!xEc>symex_!su'I!#I,8e!#HCEe!#IQA7!#J<%!sMB9and_morph!#8$8!#J~$fl!smB6mkapp2!sLB3in!#LC68ZifyInst7Inj_Z_Z!#K|Dapp!v@>9is_nonneg!sp69SatDivModCZ_mod!sP&!sW'!#U?:>pow_pos!sNC:pow!sJC6to_na!#=Kc8!#3&%!#3sc;!zT&ou!#pf`!$:J-4drCu!#3~_9sym_state01!#>0i8!#sv?3!#6k`sentry!#6kb!sl&1I!vYj!#Pe`3run!ytd!uH$!t]%!$HY=N00!#Y`@5bv_eq!#9{`regs!#7m[!wi+_reg!#=xdchang!$:DZ!sn-sr_pi!$<iZ!uJ&5sr_i!#<mainv!vyc4s_pc!sh`9mem!#M%^!v-+_log!#avU7CatExec6wbytes!#?VJ6BvBase=Z_to_le_!sc%!#96:4lxor!#jQiDI_st_top!uc^D!$,w$_!u40!#u&9x!#Dv[!$@V$4cell!sh`@cell_write_other!#hDkB!t$-same_at!#yHE6!#SZ;tra!~6b6s!$@[]!#3j+:!$Oy$_!$M%[!wA'!s7$_out_!|-&!st_>!st,ref!y'bsub_franges_here".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).

Let HL : ZRH6u DRLE_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflRle6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflRle6u_1.HREGS_via S flush sp).
Local Abbreviation LOC := (DeflRle6u_1.LOC S sp).
Local Abbreviation HPINS := (DeflRle6u_1.HPINS).
Local Abbreviation HPINST := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.DeflRle6u_1.HPINST).

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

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
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia].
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
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINST fuel dirs rds pinsx vbx pvx X.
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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UW := fresh "UW" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DRLE_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DRLE_FRAME6u, DRLE_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

Local Abbreviation fb_bufp := (DeflSlow6_6_free.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6_free.fb_len.

Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DRLE_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

(* ------------------------------------------------------------------ *)
(* +0x494: return need_more                                            *)
(* ------------------------------------------------------------------ *)

Lemma rret0_blk : forall regs m,
  HREGS regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x490)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m HRG. open_hregs HRG. open_min.
  run_open 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x49c: the break: insert := 0; Z_FINISH sets up FLUSH_BLOCK(s, 1) (ret +0x554), else +0x4e8 *)
(* ------------------------------------------------------------------ *)

Definition rbrk_pc : word := if flush =? 4 then ((waddr! AddrU.f__tr_flush_block) : word) else ((waddr! (AddrU.f_deflate_rle + 0x4e4)) : word).

Lemma rbrk_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x498)) : word) m s6u_rom) (mkst R rbrk_pc M s6u_rom)
    /\ DI m1 M (set_insert X 0)
    /\ HREGS R
    /\ (flush = 4 -> getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 1
                     /\ getr R 1 = ((waddr! (AddrU.f_deflate_rle + 0x550)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_insert _ _ _ _ Hsc) as C5932.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  pose proof (fb_sovf_ok (ds_strstart X) (ds_block_start X) ltac:(lia) ltac:(lia)) as Hsov.
  assert (RD152 : exists bs, rdn s6u_segs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at s6u_segs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  unfold rbrk_pc, DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  apartF 0%nat 1%nat A01.
  Local Ltac rb_fin Hms HDI HRG HR Hfr :=
    clear_aparts; norm_sx Hms;
    lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M [KInsert] end;
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [eq_DI; st_close idtac|];
    split; [hregs_via HRG Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec flush 4) as [Hf4|Hf4].
  - destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
    + run_open 30%nat [false; true; false] [RVal (EVar 36); RVal (EVar 35)] NoPins
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)] [ds_strstart X; ds_block_start X mod 2 ^ 64] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
      rb_fin Hms HDI HRG HR Hfr.
    + run_open 30%nat [false; false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 35)] NoPins
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)] [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
      rb_fin Hms HDI HRG HR Hfr.
  - run_open 12%nat [true] NoReads NoPins NoBounds (@nil Z) X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    rb_fin Hms HDI HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4e8: sym_next == 0 -> return block_done; else FLUSH_BLOCK(s, 0) set-up (ret +0x5a8) *)
(* ------------------------------------------------------------------ *)

Definition rfina_pc (X : deflate_state) : word := if ds_sym_next X =? 0 then ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) else ((waddr! AddrU.f__tr_flush_block) : word).

Lemma rfina_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> 0 <= ds_sym_next X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x4e4)) : word) m s6u_rom) (mkst R (rfina_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_sym_next X = 0 -> getr R 10 = zw 1)
    /\ (ds_sym_next X <> 0 -> getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
                            /\ getr R 1 = ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hstr Hbs Hsn. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_sym_next _ _ _ _ Hsc) as C5900.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  pose proof (fb_sovf_ok (ds_strstart X) (ds_block_start X) ltac:(lia) ltac:(lia)) as Hsov.
  assert (RD152 : exists bs, rdn s6u_segs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at s6u_segs m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  unfold rfina_pc, DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  Local Ltac rfa_fin Hms HRG HR Hfr :=
    lazymatch type of Hms with msteps _ _ (mkst ?R _ _ _) => exists R end; split; [exact Hms|];
    split; [hregs_via HRG Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_sym_next X) 0) as [Hz|Hnz].
  - run_open 8%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_sym_next X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    rfa_fin Hms HRG HR Hfr.
  - pose proof (sx32_u64_nz (ds_sym_next X) ltac:(lia)) as Hsxn.
    destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
    + run_open 30%nat [false; true; false] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 36)] NoPins
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_sym_next X; ds_strstart X; ds_block_start X mod 2 ^ 64] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
      rfa_fin Hms HRG HR Hfr.
    + run_open 30%nat [false; false; false; false; true] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36)] NoPins
        [(35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 63)] [ds_sym_next X; ds_strstart X; ds_block_start X mod 2 ^ 64; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
      rfa_fin Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x564 / +0x5b8: back from flush_pending in the tail                *)
(* ------------------------------------------------------------------ *)

(* zlib 1.4 (                 ; read in the 1.4 UBSan ELF, deflate_rle + 0x560 .. + 0x594 = deflate_fast+0x168..deflate_fast+0x19c; as
   D6U/DeflFast6u_5.fin4e_blk): avail_out == 0 returns finish_started (2) only when s->pending != 0 or s->wrap != 0.
   STATEMENT CHANGE: the value, and the two ranges the walk reads. *)
Lemma rfin4e_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_wrap X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x560)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) m s6u_rom)
    /\ HREGS R
    /\ getr R 10 = zw (if (cs_avail_out (ds_strm X) =? 0) && (negb (ds_pending X =? 0) || negb (ds_wrap X =? 0)) then 2 else 3)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hav Hpd Hwr. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as Z32.
  pose proof (ds6u_pending _ _ _ _ Hsc) as C40. pose proof (ds6u_wrap _ _ _ _ Hsc) as C48.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz]; cbn [andb].
  - rewrite Hz in Z32.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hp0|Hp0]; cbn [negb orb].
    + rewrite Hp0 in C40.
      destruct (Z.eqb_spec (ds_wrap X) 0) as [Hw0|Hw0]; cbn [negb].
      * rewrite Hw0 in C48. try change (if false then 2 else 3) with 3.
        run_open 16%nat [false; false; true; false; false] [RVal (EVar 35); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)] NoPins
          [(35%nat, 2 ^ 63)] [strm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
      * try change (if true then 2 else 3) with 2.
        pose proof (sx32_u64_nz (ds_wrap X) ltac:(lia)) as Hsxw.
        run_open 12%nat [false; false; true; false; true] [RVal (EVar 35); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36)] NoPins
          [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31)] [strm; ds_wrap X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + try change (if true then 2 else 3) with 2.
      run_open 12%nat [false; false; true; true] [RVal (EVar 35); RVal (ELit 0); RVal (EVar 36)] NoPins
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31)] [strm; ds_pending X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - try change (if false then 2 else 3) with 3.
    pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_open 10%nat [false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma rfin0e_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x5cc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw (if cs_avail_out (ds_strm X) =? 0 then 0 else 1)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hav. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as Z32.
  destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run_open 10%nat [false; false; true] [RVal (EVar 35); RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_open 12%nat [false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* Prologue (entry -> +0x8c) and epilogue (+0x5d4 -> ra): the frame is deflate_slow's (ra, s0 .. s11 at sp-8 .. sp-104,
   the two locals at sp-120 / sp-112) *)
(* ------------------------------------------------------------------ *)

Definition FRM (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + 120) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + 112) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + 104) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + 96) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + 88) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6u_segs m (SP + 80) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6u_segs m (SP + 72) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6u_segs m (SP + 64) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6u_segs m (SP + 56) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6u_segs m (SP + 48) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6u_segs m (SP + 40) 8 (bv_unsigned (getr regs0 25))
  /\ cell s6u_segs m (SP + 32) 8 (bv_unsigned (getr regs0 26))
  /\ cell s6u_segs m (SP + 24) 8 (bv_unsigned (getr regs0 27)).

Lemma FRM_keep : forall m1 m X regs0, DI m1 m X -> FRM m1 regs0 -> FRM m regs0.
Proof using HH.
  intros m1 m X regs0 HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27). unfold FRM.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DRLE_FRAME6u in Hsp.
  repeat split; (eapply (top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DRLE_FR6u; lia | unfold DRLE_FR6u; cbn; lia]).
Qed.

Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DRLE_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

Lemma rpro_blk : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_rle) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) M s6u_rom)
    /\ DI M M ds /\ FRM M regs /\ LOC M
    /\ HREGS R
    /\ (forall r : reg, reg_in r [2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 128, 128)] mem M.
Proof using HL HWF.
  ltac2:(KReplay.run1z (kr_t_DeflRle6u_4 ()) [] "#7?/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004gS1AQ!t8$5JS1B!s~$!tK$CO1S1Dg005hS1Eg006DS1FQ15Q1DO2dO3O2g006gS1Gp,1SO1O3Q!t-$Q1@f1Q!s|$Q1BQ11!sw&HO1S1IQ1EQ!sm&I!sm&Q1Gp,5flush!sl12!sl-!ue,J!si-J!si/2sp!sf13!sf-3O1!s^-!s7%!sc$S1KO2p,2raO3g007kp,3ROMp,3memp,1Sp,1pp,2zpp,2ds!tx'!sX$!tB$g0099S1Lg00:NS1Mp,2HHO<g00;`S1N!suC2spQ1LQ1!sI+!s+%2dsO<S1Of0Q1Og00<iS1Pg00=Dg00>ES1Q!v5'!s%+1!y:71!s/11!ve+RO1S1SO1S1TO1S1UO1!s$'S1VO1S1W!s8,!s<%X!t@71Q!sO5Y!ti:1Q1V!sR1O1S1Zg00?Q!v9=O6S1[!v^1g00@ZS1\g00A7S1]!vM%1!tE$!{t$^O2S1_!vj/;S1`Q!v`$BV!wYXg00C_S1a!t:&g00E9S1b!s5,FQS1c!s5,GiS1d!s5&O?S1eQ1PQ1?g00IAS1fg00I_S1g!u1+!s0'O3S1h!sR%Q!sM$K9S1i!sM+i!sM-j!sJ%Q!uw-]!sE-kO2S1lO2S1mO2S1ng00LVS1oQ1>!s%$o!~k%M0S1pQ!#3k%8!wZ%qO1S1rpB1000S1sQ1s!vZ%MRS1tQ1Qg00NUS1up,2fxf9!|v$<!xd-1!s/=;O1S1vO1S1wO1S1x!y#3O1S1yQ1EO3S1z!wA+OVS1{O5Q!tA'1!tA4!zP/!s/%!t%8|!t%&}f0Q1{O5S1~O3!w5$!}`Mf0f0!}X'20!v8%PaS21f0f9O2!s7%R6S22!sm%2spf0O3S23!sA%SBS24!sA%!#3S'spf1O4S25!tZ$6Q15O1S26!yH%TPS27g00U0S28f0g00V7S29Q26!#58&J!uM%2:Q!s=0B!x@$S2;!sE&<!sE41!|@%2=O1S2>!sM&?!sM1D!s=&@!s=1I!s=&A!s{42Q!sv%BO1S2C!sM&D!tJ6!sM%EO1S2F!sM&G!st61CO1S2HO1S2!tC'J!u@7C!xR$2K!sJ&L!sq7!sl$MO1S2N!sM&O!sq7!sM$PO1S2Q!sM&R!st72Q1RO1S2SO1S2TO1S2U!sU&V!ue7S!to%W!sJ&X!sJ4!si$Y!sE&Z!tg7!si&[!sJ&\g00VWS2]Q26O1O3!s$?S2^O2g00W7S2_O3S2`!#;r,f1O2S2aQ1@f;f1O2O3!~]%i20!~h$120g00WWS2bQ29g00X^S2cQ1fQ1fO2S2dg00Y>S2e!s9%g00Y^S2f!|E&BQ!~R$2gO2S2hQ2gO4Q2]Q2dO1S2iO3S2j!}/%!|7%kO2!s$,i211MpB0121O2i221R!s3$2O2f0Q1`Q1n!|B$eQ1mQ!#54/!#4f%Q1tQ1Q!#3A'=Q!#3^&!~_$Q!~_'!~$$Q!}{$=!}{$Q!}f$Q!}I%26Q!vM+!vD%?!vD/!v?%Q!u/1!u&'!t}/!tt%PQ1hQ1l!t}GA!t}EA!t}GC!t}X!tt%PQ1jQ1k!t}GE!t}EE!t}GG!t}XjQ1kg00Z;!ta$XQ1YQ1ZQ!#>}2Q!#>Y/f=O<!#7>$[@!s]/!#8W3dsO8S2l!sR%\KQ1Q!sI/2dsO4S2m!sE%]US2n!#=+'Pg00^l!sW/p!sW+o!uv$b!ts-3memO3S2p!s_%`5S2q!t8,g00a9O3S2r!s_$q!#;i'bAS2sp,1pO1Q1!~=$t!#=w$cNS2u!v{$r!|r+1g00cgS2vQ1qO1S2wO3O1Q!sM21O1Q!s@%!~i'31x!wR$3S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!xR&lQ2~!yMGJ!yMEJ!yMGL!yMW!tt&PQ2mQ2}!t}GN!t}EN!t}GP!t}X!tt%PQ!yx,2|!u+GR!u+ER!u+GT!u+X!t{0PQ2oQ2{!u+GV!u+EV!u+GX!u+X!tt%PQ2pQ2z!t}GZ!t}EZ!t}G\!t}X!tt%PQ2rQ2y!t}G^!t}E^!t}G`!t}X!tt%PQ2tQ2x!t}Gb!t}Eb!t}Gd!t}XtQ2!zN$e!#7@$dIS30!#7|'g00eLS31!#7%&!#Vb$g00fTS32g00g3S3!s8%gRS34Q1fQ!#P]'O2S35g00hdS36!s@47O7S38Q1PQ!t>1j6S39!t>'JQ32!s%$!#U7$3:Q!t2&b!sp-;Q!t,&!s;/<O7S3=!t,5k<S3>!t,-!sx+c!sc-?!sx'!s;/@O7S3A!vD%lB!sz/mMS3B!sz%!#Mr%1SQ!#S/+6S3C!s]%nS!#;v,2zp!sK-4S3D!sK%o\!sH93S3E!sH$110!#UDW!sr-<S3Fg012=!s7$!w_,!vb,!ur,!s]-5S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3M!{VGg!{VEg!{VGi!{VW38Q3M!y,$=Q3L!t}Gk!t}Ek!t}Gm!t}X!tt%PQ3AQ3K!t}Go!t}Eo!t}Gq!t}X!tt%PQ3CQ3J!t}Gs!t}Es!t}Gu!t}X!tt%PQ3DQ3I!t}Gw!t}Ew!t}Gy!t}X!tt%PQ3EQ3H!t}G{!t}E{!t}G}!t}X!tt%PQ3FQ3G!t}Fp+01@!u$D!sL$!u'Fp+01B!u-XF!#6e$3GS3N!tZ%O1Q1P!#6s-!s7$Q2bg014V!#7$?!#6=,8!#74-O3S3O!sk$!#L]%Q!#VW'LO2Q1LO3S3PQ2xO2S3QO2S3RO2S3S!viMD!viHD!viJF!viT!sQ%f0Q!vd-3S!vg53R!uJMH!uJHH!uJJJ!uJ\!u951PQ3OQ3Q!uBML!uBHL!uBJN!wf^!u-$1PQ!z-$!u7MP!u7HP!u7JR!u7^!u-&g015`g016;S3T!wc'g017TS3U!s6'f>O3Q!sE08i!s6-Q!sP-?O3!s5/2!v9$!#o+%Q35Q1\Q1J!#oM,2S3VO3S3W!sL-;!#om/3X!sA-?!#oa/3Y!sA%g019Dg01:R!#3A,1S3ZQ3ZO3S3[!sh+g01;kS3\g01<HS3]g01<hS3^!sA%=H!sf/O2S3_O1S3`g01>c!t%1aO2S3bQ3bO3S3c!#5T$@@S3dg01@\S3eQ!sI%fQ3dQ3`Q3`O2S3gO2S3hO2S3iO2S3jO2S3kO2S3l!yVJW!yVHW!yVJY!#8:WWQ3lQ1PQ3XQ3k!u-J[!u-H[!u-J]!u-X!t}%PQ3YQ3j!u-J_!u-H_!u-Ja!u-X!t}%PQ3[Q3i!u-Jc!u-Hc!u-Je!u-X!t}%PQ3cQ3h!u-Jg!u-Hg!u-J!#L]X!t}%PQ3fQ3g!u-Jk!u-Hk!u-J!#LfXfQ3gg01A:S3m!#6l&f!#Tz-Q!#W<2!#U~&f0Q37O7i241z!sx$4ftQ3VfEO6!sfHQ3V!sg$Q!tG&;!tG4!#WE-:f0Q3<O7!t8&q!#8<+fB!t?3!s^0!sO,!sf$!t<'?!t<4>!t<3@!t<+n!#97+f?!t<3!#X40!$&M+3@O7g01AV!$23R!#VP&2HHO<!yO$PQ3dQ1L!$3m$2Q3d!$2[%1BiS3nQ1J!#x/&!s%/!#Zi%oO1S3pO1S3qO1S3rO1S3sO2S3tO2S3uO2S3v!t3,3ep,1SO2S3w!s5$\!#YZ$!$0a:2Q2PO1S3!$%e3S3yO2S3zQ!t5%{O2S3|!t5%g01CFS3}Q3e!y2+O2S3~!t?%!yF,3VO2!sf$O2S40!tr/!xQ+!v'$!s[$9!s[71!s[1>!s[3!x%+!#?F$!#>c'2!sj-2!sj0!#p4&O2S43!sm&!#pH-2S44!uj%45O2S46!tP1B!sd,7!tS'B!|,-!w'-!x#$4!$/z$49!s,%:!tf-;!t$/g01CbS4<!ym$!uX-!s8+Q3b!sb-=!s_/DhS4>!s_-}!s_$!s8'!#`E%3Z!v30?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!#4e$3vQ4F!#5fH23!#5fF23!#5fH25!#5fW!t}%PQ3|Q4E!u-J7!u-H7!u-J9!u-X!t}%PQ40Q4D!u-J;!u-H;!u-J=!u-W!t}&PQ41Q4C!u-J?!u-H?!u-JA!u-X!t}%PQ42Q4B!u-JC!u-HC!u-JE!u-X!t}%PQ46Q4A!u-JG!u-HG!u-JI!u-X!t}%PQ4;Q4@!u-JK!u-HK!u-JM!u-X!t}%PQ4=Q4?!u-JO!u-HO!u-JQ!u-X=Q4?g01EmS4Gg01G=S4H!$-4/Q3yg01HHS4Ifnp+01bQ1Eg01IYS4Jp-0Q1fQ2]g01J5S4KO1g01JaS4LQ!s3&KAS4MQ1ff1O2S4Ng01K_S4OQ1f!sE$L=S4Pg01LaS4Q!s;'MLS4Rg01MkS4SQ4Sg01NKS4Tg01NkS4UQ!sQ&Q4RQ!sG$Q!sB$OOS4V!sB:P3S4W!#Tw$P^S4XQ1fQ3eO2S4Yg01QAS4Zg01QhS4[Q1fQ13O2S4\O4g01RKS4]O7S4^g01RkS4_!t27f3O6S4`O7Q2vQ4SO1Q4^O8g01SO!sU,TO2S4ag01T1f0f2g01TcS4bQ27g01U=S4cO2S4dQ1?!s9&]f0f2O2Q4cO3dg01VI!u/%f1O3O4S4ei254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xq$8i294__p!s4%9S4f!x>&!#>t&f0O2f!#?L&ef!yQ$!yt+8!s+$9S4gf0Q3{p,1SfKO3i2:7__arith!tA$:i2;;liafast_de!te%;Q1EQ!yU-!yC$Q!yK&Q4NQ!y7&Q4P!w27Q!xq9Q4`Q!xo9Q!xj'VhS4hQ1fQ4\Q!xs&yO2O3S4iQ!xp$WKS4j!sG$!sD$1JO2S4kQ10Q3rO1O3S4lO4Q4]O7O7S4m!x[,!tF>Q!t'$Q!s~&kQ1<O3S4n!sn'8Q4aQ4e!x0%!w|%!ws%!wk%!wc%!w`+f1!#Cz$f0!u1$!#C1'o!s=&1!s=&!#JM';O1S4pO2S4q!x-7f0Q3w!x''!wx%!wi%O:!#I;$WnS4r!t'$zg01XHS4sQ4HO1O2Q!s>$g01YMS4t!s;$!#Jt$!sT$y!|n&uO2!sQ'!si%ZRS4v!si0Q3\Q!s9&!#GE+2TO1S4w!#G8$xO2S4y!t+&!sy%O2Q4GQ!#4\,!#Ho-Q4Ifo!#ZB%EQ4JQ4fQ!zg$45!sM+f<!ug1g01[Z!#Nj%3HW!#FW&d!#R/'!$RX+2Q3}!$Rq,!w3,9O1S4z!tm&!{J/!{M5g01\i!y$$MQ1ff2O2f1g01]GS4{!y_$O4S4|!{p[!#4R84O6!zhB!|'&g01]e!s1$!#5e$!$^Y%2S4}!|$'^O2O3O3S4~!{C$!{},!{zJ!s]%!{lKi2<4__x!#:Z$<!{z1!{}$2!{}+1\f1!tm%!|+'!|%+1\f2!sA'!{u8<!{{+43!xO-!yI+=O4!yI/i2=1H!s1$=!|=$!{5&44Q!|32Q!|-&!#Pg,!yp$_!|3%50!|3-44Q!|-34y!s_/!sT%O2g01^HS51!tG,3z!|N'!#Ux-!$Xl1!|l%E!#Ty2!#U',5!t[,!#Ui;1!s50!su%S53!sx;4!}r0!t}-X!~c/1XQ!~I$55!~I2S56f1!uh$_US57Q56O1Q!up/44Q!u+-54!vN5!sO,!tB-55!vw7S58f!s6$7Q58!}`$`d!#Z|c3!#Yl$!$hS%2S59Q3d!s6'!w-$4O1S5:O2S5;!ua$b4Q1L!t@/2sp!tE32HLO8!#n}'cDS5<p,1SQ2;O2S5=Q3eO3g01cd!sqK3}!#[c'g01e4!s^P!#XH,g01fG!u6PQ5<!#Xt+!u6%>!u6'gZ!tVQ!xC,g01hk!scL~g01j:S5?!#G{%[Q1KO2S5@!$$/$!#YB&k@S5AQ1<Q5@O2S5B!#8_$5BQ4q!z%$!sf+\!$YO%!#A$$!$m0$2;!$mh%S5C!s}-Q!sx&CO2S5D!sx&D!sx4]!sx'>!sx->!sx+E!sx6EO2S5F!sx&F!sx4^!sx'C!sx-C!sx+G!sx6GO2S5H!sx&H!sx4_!sx'F!sx-F!sx+I!sx6IO2S5J!sx&J!sx4`!sx'!$r;,2!$r;&S5K!sx6!w~$L!sx&L!sx4a!sx'K!sx-K!sx+M!sx6MO2S5N!sx&N!sx4b!sx'N!sx-N!sx+O!sx6OO2S5P!sx&P!sx4c!sx'Q!sx-Q!sx+Q!sx6QO2S5R!sx&R!sx4d!sx'U!sx-U!sx+S!sx6SO2S5T!sx&T!sx4e!sx'W!sx-W!sx+U!sx6UO2S5V!sx&V!sx4f!sx'Y!sx-Y!sx+W!sx6WO2S5X!sx&X!sx4g!sx'[!sx-[!sx+Y!sx6YO2S5Z!sx&Z!sx&g01kj!#8W]Q33!#o|'1EQ4Jg01m9S5[g01mdS5\!sG-!tI%3e!#ET&O2S5]g01n<S5^g01naS5_Q1fQ5\Q3]Q3}g01o@S5`!sj$eQ4bQ!#RA%!tA,!#FF%!sA%!s~-aO<!#NC4!#E[$!#EV+!#CS?Yg01obS5b!#DL&!t',c!#Ch%!#Cf:Q5]f0!#B3$O4i2>7!#P;%!s9$>!#I5%5[!u^$!#sX&2!s%7:O1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5j!vt%!v#'2>O2S5kQ5^Q!vj1Q5`!vT45aQ5jQ2>!v]&2>O2!vUc5cQ!vP+!sv$!vHCk!vH,!v=%O@g020Ig021PS5lQ2dQ33g021lQ1L!#;39O6S5mQ!$jc&Q3eQ3eO4S5nO4Q!si&!uq&5mQ5nO4O2g023?g023`S5og024hS5p!$N1,25nS5qp+02ig0272!uG$9Q1f!#?r$9!s6$h!s9'!#A%%2]!#LU$!$mN$5rg027OS5sO3S5tg028VS5u!$Lz-!${@+29bS5v!s5,;BS5w!#N[&4S5xg02<bS5yO4S5zO3S5{g02=fQ2_g02>ng02?`!#vK&!#v?$5|g02@hS5}!yu:!s%R5jO1S5~O1S60O1S61O1S62O1S63O1S64O1S65O1S66O1S67O1S68O1S69O1S6:O1S6;O1S6<O1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO2S6Gg02B0S6HQ3e!v1$6IQ2]Q5oO1fC!#D]&2C8S6JQ5zQ6GO2Q!s1&!sY&2O3eQ!xS-!sB$IO4eg02D<Q5oQ5{O2O6g02D]S6K!sO029Q5oQ!tB,O3S6LO4S6MeQ6Mg02Ed!sh$!t,/!yU$jQ5tQ5xQ!x$$6NO3Q6Lf0O4Q!t//6NQ!st%OeQ6Og02G2S6!$7&$=!#8@%kQ2@O2S6QQ!%2Y-!sJ4AO2S6R!%2;1S6S!sQ6:O2S6TQ1GQ3\!{2$gO2S6UO1S6VO3S6WQ4JO2S6XO2!u?%6PQ6SQ6X!{|$!s4$WQ4Jg02GMS6Y!t&$!%2o&!s3$?Q1=f0Q6VO3i2?1bpB012?g02Gk!}`$=Q1G!sY'Q6U!#7l&=!#Qz$Q1G!#Vp&Q!#_9A!#7o?\g02HHS6Z!#Ua$g02HoS6[Q!#^q-!uq%\O3S6]Q!s-%^!#4iA!#Ts$!u#$?Q1ff0!vd$ff0!ss&_!s-&`O3!#T<$f0!v:&!#Su-!sc%!ux'O3eO8Q6Tp+02hO6Q1EO4O4O4!x',!xm$!{>$!ys$k!ys0aQ6FO2!y/1!xz$Q6JQ6aQ!~g+!|e%bO1S6cO1S6d!s\4T!s\+g02IRS6eQ5}Q!sY%fQ6HQ2gO1O2S6g!sa&4J!#Pw%6heQ6heg02JZQ6a!z&&9Q2c!wC%KbS6iO2S6j!#7W%6iQ1DQ6FO4Q29Q!s=0IQ6d!s=6JQ6!${P%6j!#6l'6kO3S6leQ6lQ6!$#F$wQ3}p!$+46!s%~!s%aw!#Ve36mO1!s$~1S6nO1S6oO2S6pO!$+a1hO2S6qQ3}Q2hQ!sJ%rO2S6!#r[$PQ59!w$$!#UG,RO1S6tO2S6uO2S6v!#3I%wO2Q6!wX$6pQ!#cE0!#k-%g!#c@0Q!#jla!#i=J\!#@=+!uV%x!#i:V4oQ3}f1!si$!#h^>!u[2O4Q6PQ6sQ6w!s/$qQ6rQ!#m]x!u{@!#F^'!zI/1Q!$19$!y?,yO2S6zQ4ZQ4\!vD&S6{Q4`O7S6|!w7JYQ4ZQ6]!#m@XQ3dQ6yf0O2S6}f1O2S6~!zj'ff1!#6p$70!wK;up,2spfk!z%q!#qoWQ4\!#h2/S71O7S72!vdI6]Q5bQ!zjY!#p~%f0!$7S$73O2S74Q3}Q70!{#>dQ6y!$<t%S75!vg8!{5&vQ4JQ6!~{$6u!~K25;!#34&fI!wL~!wLS!{g$5:!#Ku'!#l`K!#3E-t!se,!wVY!tO$2!#3P%t!wO:59!v`;O4!#>n0!#`j'2LjS76!#>p%l!#>p-77Q6EO2S78!#PT$78!xp$!#8U176Q77Q6bO2S79!sO&9!sO>cO2S7:!sO&:!v7%2!#>_+7;eQ7;eg02MnQ77!#>Z%5_Q1fO2S7<Q2e!#Qr%6EQ6oO4S7=Q29Q!s@0b!s@&>!s@4cQ6tO4S7?Q2]Q7<O1S7@!#>a%7AO2S7BeQ7BQ6P!#3Y+3eQ!#NU8Q!#NP'Q!#NK'Q33f0O6S7C!uX&CQ1BQ1wO1S7D!uW%E!wt$!#B,$!t2Z!$K/&O6S7!#cn%7FQ1BQ6mO1S7G!t7%H!t7%S7I!t:_:!t5%!#c1%7JQ!t,'K!t,'L!t,^5d!t,%M!t,&M!t,+N!t,'O!#>d$7PO2S7QO2!#DW$O7!t2,f0O2Q7Ee!|H$3Q6PQ7IQ7Q!sO%POS7R!tT,!sR%H!sR/LQ7!u6$7R!tq,!sM%K!sM/O!#K1%7R!u6,!sM%N!sM'!|p'!|r&f!|u/QgS7S!|u&n!|u0T!yK%3S7U!u|&UQ!yC%!y@97SQ7T!xs-3S7!#b;%7V!v]&!s_@:!sZ%W!sZ&W!sZF!wm$3S7!#bQ%7X!sZ1!}t'O2S7YeQ7Yeg02Rl!ud&m!ud-!}G333Q7D!s=6!#Z/%7G!sB6:!s=85d!s=%!~-'O3O2S7ZeQ7ZQ6Pg02T5S7[!#S[+7TQ2eg02U=S7\Q27g02VCS7]Q6fQ2;Q2gO3S7^Q2_O4S7!s'$`Q1PQ!si4Q!sd$Q!s_%!#A]-3p!#AS'7a!sv&bQ4cO4S7!s'$d!svE4:Q7aO3S7e!s_&fO4S7g!tWLU!tM%hQ4:O3S7i!sl&jO4S7k!tMFxQ7hO3S7l!s_&mO4S7n!u~N2M!uy'oQ4xO3S7p!sq&qO4S7r!sqOHO1S7!$gX$7tQ7oO3S7u!st&vO4S7w!stOB!tg'xQ7tO3S7y!sq&zO4S7{!v;FpQ7!uH$|!s_&}O4S7~!tRH49O1S80Q4pO3S81!sg%82O4S83!sgIwO1S84Q80O3S85!sg&6O4S87!sgH7sO1S88Q84O3S89!sg&:O4S8;!veI:O1S8<Q88O3S8=!sg&>O4S8?!sgE2UQ8<O3S8@!s_&AO4S8B!s_F;Q4zO3S8C!s_&DO4S8E!wuFzQ2UO3S8F!s_&GO4S8H!#9S$8IO2S8!s0$KO2S8LO2S8MO2S8NO2S8OO2S8PO2S8QO2S8RO2S8SO2S8TO2S8UO2S8V!#Qz%dQ3e!#^p&;O2S8WO2S8XQ3dQ6UQ4qO2S8Y!#FMa!#MeP!$4Q$6]!#]c&!td$ZO3S8[!#J}&8\!#EkHS8]!u'&!#Mp'3\Q70!s{&^O2S8_!$A%58`!#Mw,mO3S8a!#Er-S8b!v0b!#M1K^!$6C/S8c!#H\O74!ul$!ui%g!$5j%S8d!#HZ7!#Lv&!uf$e!#HZ2!yA-6JQ7TQ6fO2S8!wf'gO2S8h!t<&8f!t</iO2eg02WIS8jQ7TQ7^O2eQ27p-0g02XNS8k!{_'_O3g02XkS8l!|%/g02YoS8m!sM-S8nO4Q!sw%8nO2n010!s#$20101eQ7`eQ6PQ7dQ8V!#_#&!{Q-7aO2S8oO2Q8Y!$>E'!#;<$2S8p!$Hn&2ZLS8q!tY,1GQ8oO1S8rQ5iO4Q4cO3S8s!#fWJ!#OSO6{Q71O7S8t!yA,!#X]V!|b7!uu%uO3S8v!yq+wQ8c!#OTDQ!#BK$6}Q73O2S8x!vy070!t&&yO2S8zQ8d!#O_0!#g\%fmO2S8{!yz/Q6PQ8pQ8s!vi&!#w^_8uQ4ZQ6\!#wVB8p!#wV&!s+$>g02[LS8|!x`,8oQ5i!#5Ul8w!#4gJ}!#4g+8z!#4Q6~Q!#4C0!#4@~!#4@,!y`%8vQ8ZO3S90!$CkO!uS&91!#4N28yQ2;!$C::9S92Q!#4@0!$#\'g02\[S9!$'=+5iO!$BX$!$#%&;O2S94!$#%+93Q3]Q3dg02]5!s]+!$#'-iQ2;!$#'&!sd$5!$#-e4ZQ8Z!zNC94!#~~2S96Q1!$lU&8o!$-|$f0O2S97!#LJ$97!v_$oQ3]Q5iO1S98O2S99O2O2p!%2E$g02]WS9:!sm31O2S9!uX$<!sp$;Q99O2S9!%i1%!s<+!t-%2;!#MI%9>g02^>S9?Q9<Q9=!sO31ff0!#Po%2;O1S9@O2S9AO2g02^gS9BQ9<O1Q5^Q1!$$o$}!sY/!s4$!wo$BQ3}f1f0O2O1i2@1y!sH$@!sN%S9C!u#$!wp'!u>%DQ99Q9Ag02_ES9E!sp&!s%/3\!t;/!s19!sJ$Q1f!t%%g02_!#x0$fg02`NQ3\!td&4O2i2A1m!s]$Ai2B1n!s1$BS9FQ8oQ8o!tk&8oO2Q98Q9@g02a2!zH&!t_&]Q3]!tW:5_!$2E&]f0O!$`h&3!za&95O<S9GOBO<O6f0O4Q!w`$aWQ3_O1S9H!#7>&`O2S9Ig02b<S9J!$Dm+9KQ!$xm%e!s7&L!s4&5=!}>-000S9Mg02bmS9NQ1JQ3sO2S9OQ!$4o%JO2S9!#8T'sO!$50&3t!sl3Q!sK&!sY%R!#|^$cUS9S!s}%f1O3pB0000i2C2Ha!uf$CS9TQ!sS$!t1'!#b,0CS9UQ!tg%4pO2S9VQ!t\+4p!t\+!#3b/!t\$W!s|&!tL%4p!tL,!tF'X!tF0!#4L1CS9YQ9J!$FR19ZQ47Q!vh,>!tD3!$Sw$!#7J5|!#ouv8vQ4ZQ4}!#4%'!#8'?}Q5bQ90!#g_5!tIV!$#|'6zO3S9\!tWT!#9b$9!sg%!tb+S9]!#9^G<!|r'!xz%\Q6_!#@'$9^!$cz$}f1Q3\Q9^!x#&_O2!#D:'2ff1Q6yO2S9`f!#i>%2!sT$`!s=$!#5_$a!#:J3<f0!#6[%:O2!#@z$8O3S9b!#7}$i2D7__sat28!s7$Di2E!s7&9!s7$Ei2F!s7%3!#8X$Fi2G!s7&!$&I$Gi2H!s7&2!s7$Hi2I!s7&!#j`$Ii2J4cstr!s4$Ji2K3Hx!st%KO2i2L2Hx!v@$L!#3U$O8!#k+2!#I;%!vL%cO2Q8i!v8%!#GA&Q!#G<19cO1g02d9S9dQ2fQ2g!sc$O1!#GK%O2O2eQ!#IL0Q7bO4!#J#%Q!#Iz+cO3!sO3!#Ip+cO3S9e!#Ip'9e!#Ip5d!#Ip$gQ8U!#Ip54:O2S9f!#>c$8o!$Dy&!sL%!#]U$2S9g!u]:fO1S9h!#Is,9i!#Is`!#ITv!uY%jO3S9k!#IT&9l!#3,G!#CO'!#I~G!#Is4!tI%mO2S9n!w#$y!w#&!|7/Q!#Ip49gQ9i!#Ipf9jQ4ZQ8u!#BHCg!#Ip0Q!#Ik-9f!#Iko9l!#G>Jo!#Ik+9n!#G-6p!#Ik~!#IkB9k!#Ik%q!#IkWr!#Ik29m!#Ik@s!#Ik2!#G2-9fQ!#G$09fQ!#Fx$t!#Fx,Q!#Fs'9!#DQ&u!#Fi&tO2S9v!#Fi%u!#F@+9f!#Fi,wQ9?Q9uQ9v!sJ3!#FT$xO2Q9BQ9u!#FO?!#F&'9DQ9tQ9xQ!#Er^9F!tN$!#Eu%Q9f!#E3&Q!#D;0wQ9HQ9IQ9KQ9MQ9OQ9QQ9TQ9UQ9VQ9WQ9XQ9YQ9ZQ!#?y~!#?y59k!#?yTq!#?y4!#>E]!#4U$y!#>E0!#Q9$S9zO2O2Q!#=r6Q!#=]&!s+$D!s+$E!s+$F!s+$G!s+$!$mF$I!s+$J!s+$K!#I/%!#<^B!te%{!#::$9c!#::,!#:/;{O1Q!#<a$7a!sf$!#<aAe!#<a6f!#<a>fO3S9|!#<a+|!#<a5g!#<a$kQ8T!#_S6hO2S9}!uM&f!#<a07!#=%&~!uX:}O1S:0!#<a,:1!#<a~!#<aX!uY$:2O3S:!#F#&S:4!{mH!#<ab!tI%5O2S:6!w#$m!#<aI~Q:1!#<af:2Q4ZQ9j!#<aC~!#<a>}!#<ao:4!#:4I:7!#<a+:6!#9|5:8!#<a~!#<aB:3!#<a$:9!#<aV::!#<a2:5!#<a?:;!#<a?}!#<a2}!#<a$:<!#<a8}!#<a$:=!#<#%:<O2S:>!~Z%!s<+!so%!#<a':?Q9?Q:=Q:>!sJ39@O2S:@!#<a$:=!#<aK:<Q:@!#<ac}Q9}!#<a&}!#<a8:?!#<a~!#<a]:3!#<aS:9!#<ao!#4U$A!#<a/:A!#<a$:B!#<a~!#<a?!te%C!#::%{!#<a-!#:/9:C!#<a'4:!sf$!#<aAi!#<a6j!#<a>jO3S:D!#<a':D!#<a5k!#<a$nQ8S!#RD6xO2S:E!uM&}!#RD1x!um&F!uX:EO1S:G!#<a-H!#RD~!#RDY!uY$IO3S:J!#<a'K!{mH!#RDc!tI$LO2S:MQ3dQ:5!#<aH:FQ:H!#<agIQ4ZQ:!$mfC:F!#<a=:E!#<apK!#:4JN!#<a,M!#9|6O!#<a~!#<aCJ!#<a%P!#<aWQ!#<a3L!#<a@R!#<a>:E!#<a1:E!#<a%S!#<a7:E!#<a%T!#<a&SO2S:U!#<a%T!#<=+:E!#<a,VQ9?Q:TQ:U!sJ3!#<a$W!#<a%T!#<aLSQ:W!#<ab:EQ:E!#<a%:E!#<a9V!#<a~!#<a^J!#<aTP!#RDpxO2S:X!#<a0X!#<a%Y!#RD~!#RD@!te$Z!#::$:C!#::,!#:/;Z!#RD+!#:z$!#<aAl!#<a6m!#<a>mO3S:[!#<a+[!#<a5n!#<a$rQ8R!#RD6oO2S:\!uM&E!#RD1o!um&]!uX:\O1S:^!#<a-_!#RD~!#RDY!uY$`O3S:a!#<a'b!{mH!#RDc!tI$cO2S:d!w#$L!#<aI]Q:_!#<ag`Q4ZQ:I!#<aC]!#<a>\!#<apb!#:4Je!#<a,!$=T5S:f!#<a~!#<aCa!#<a%g!#<aWh!#<a3c!#<a@i!#<a?\!#<a2\!#<a%j!#<a8\!#<a%k!#<a&jO2S:l!#5%%k!#<=,\!#<a,mQ9?Q:kQ:l!sJ3!#<a$n!#<a%k!#<aLjQ:n!#<ac!tQ$!#<a%\!#<a9m!#<a~!#<a^a!#<aTg!#RDpoO2S:o!#<a0!$5Q$S:p!#RD~!#RD@!te$q!#::%Z!#<a-!#:/:q!#RD+x!sf$!#<aAp!#<a6q!#<a>qO3S:r!#<a+r!#<a5r!#<a$wQ8Q!#<a6tO2S:s!uM&\!#<a1t!um&t!uX:sO1S:u!#<a-v!#<a~!#<aY!uY$wO3S:!$u6&S:y!{mH!#<ac!tI$zO2S:{!w#$c!#<aItQ:v!#<agwQ4ZQ:`!#<aCt!#<a>s!#<apy!#:4J|!#<a,{!#9|6}!#<a~!#<aCx!#<a%~!#<aV;0!#<a3z!#<a?;1!#<a?s!#<a2s!#<a$;2!#<a8s!#<a$;!#;J$;Q;2O2S;4!~Z%!s<+!so%!#<a';5Q9?Q;3Q;4!sJ39@O2S;6!#<a$;3!#<aK;2Q;6!#<acsQ:s!#<a&s!#<a8;5!#<a~!#<a^x!#<aT~!#<aptO2S;7!#<a/;7!#<a$;8!#<a~!#<a@!te$9!#::%q!#<a-!#:/9;9!#RD+o!sf$!#<aAu!#<a6v!#<a>vO3S;:!#<a';:!#<a5w!#<a${Q8P!#<a6xO2S;;!uM&s!#<a1x!um&<!uX:;O1S;=!#<a,;>!#<a~!#<aY!uY$?O3S;@!#<a&;A!{mH!#<ac!tI$BO2S;C!w#$z!#<aH;<Q;>!#<af;?Q4ZQ:w!#<aB;<!#<a=;;!#<ao;A!#:4JD!#<a+;C!#9|6E!#<a~!#<aB;@!#<a$;F!#<aWG!#<a2;B!#<a@H!#<a>;;!#<a1;;!#<a%I!#<a7;;!#<a%J!#<a&IO2S;!&;:%!s<+!so%!#<a+LQ9?Q;JQ;K!sJ3!#<a$M!#<a%J!#<aLIQ;M!#<ab;;Q;!$[?&;;!#<a9L!#<a~!#<a];@!#<aS;F!#<apxO2S;N!#<a0N!#<a%O!#<a~!#<a@!te$P!#::$;9!#::,!#:/;P!#<a+t!sf$!#<aAy!#<a6z!#<a>zO3S;Q!#<a+Q!#<a5{!#<a$~Q8O!#}b6pO2S;R!uM&;!#}b1p!um&S!uX:RO1S;T!#<a-U!#}b~!#}bY!uY$VO3S;W!#<a'X!{mH!#}bc!tI$YO2S;Z!w#$B!#<aISQ;U!#<agVQ4ZQ;?!#<aCS!#<a>R!#<apX!#:4J[!#<a,Z!#9|6\!#<a~!#<aCW!#<a%]!#<aW^!#<a3Y!#<a@_!#<a?R!#<a2R!#<a%`!#<a8R!#<a%a!#<a&`O2S;!'DI%!s<+!so%!#<a+cQ9?Q;aQ;b!sJ3!#<a$d!#<a%a!#<aL`Q;d!#<acRQ;R!#<a&R!#<a9c!#<a~!#<a^W!#<aT]!#<ao!#4U$e!#<a0!$q+%;f!#<a~!#<a?!te%g!#::%P!#<a-!#:/:g!#<a+x!sf$!#<aA|!#<a6}!#<a>}O3S;h!#<a+h!#<a5~eQ6PQ83Q8N!#<a580O2S;!$~H%;R!#<a08!#9'&j!uX:iO1S;k!#<a-l!#<a~!#<aX!uY%mO3S;!#5m&S;o!{mH!#<ab!tI%!va$q!w#$Y!#<aIjQ;l!#<agmQ4ZQ;V!#<aCj!#<a>i!#<apo!#:4Jr!#<a,q!#9|6s!#<a~!#<aCn!#<a%t!#<aWu!#<a3p!#<a@v!#<a?i!#<a2i!#<a%w!#<a8i!#<a%x!#<a&wO2S;y!#5%%x!#<=,i!#<a,zQ9?Q;xQ;y!sJ3!#<a${!#<a%x!#<aLwQ;{!#<aciQ;i!#<a&i!#<a9z!#<a~!#<a^n!#<aTt!#<ao!#4U$|!#<a0|!#<a%}!#<a~!#<a?!te%~!#::%g!#<a-!#:/:~!#}b+p!sf$!#<a@81!#<a582!#<a=82O3S<0!#<a'<0!#<a483!#<a$7Q8M!#<a64O2S<1!uM&i!#<a14!um%<2!uX9<1O1S<3!#<a,<4!#<a~!#<aY!uY$5O3S<6!#<a&<7!{mH!#<ac!tI$8O2S<9!w#$p!#<aH<2Q<4!#<af<5Q4ZQ;m!#<aB<2!#<a=<1!#<ao<!#:4J<:!#<a+<9!#9|5<;!#<a~!#<aB<6!#<a$<<!#<aV<=!#<a2<8!#<a?<>!#<a><1!#<a1<1!#<a$<?!#<a7<1!#<a$<@!#<#%<?O2S<!++=%!s<+!so%!#<a'<BQ9?Q<@Q<A!sJ39@O2S<C!#<a$<@!#<aK<?Q<C!#<ab<1Q<!&Ln&<1!#<a8<B!#<a~!#<a]<6!#<aS<<!#<ap4O2S<D!#<a/<D!#<a$<E!#<a~!#<a@!te$F!#::%~!#::,!#:/;F!#<a'8!#6|$!#<aA5!#<a66!#<a>6O3S<G!#<a+G!#<a57!#<a$;Q8L!#<a6!}M$H!uM%<1!#<a18!um&I!uX:HO1S<J!#<a-K!#<a~!#<aY!uY$LO3S<M!#<a'N!{mH!#<ac!tI$OO2S<!#5?$8!#<aIIQ<K!#<agLQ4ZQ<5!#<aCI!#<a>H!#<apN!#:4JQ!#<a,P!#9|6R!#<a~!#<aCM!#<a%S!#<aWT!#<a3O!#<a@U!#<a?H!#<a2H!#<a%V!#<a8H!#<a%W!#<a&VO2S<X!#5%%W!#<=,H!#<a,YQ9?Q<WQ<X!sJ3!#<a$Z!#<a%W!#<aLVQ<Z!#<acHQ<H!#<a&H!#<a9Y!#<a~!#<a^M!#<aTS!#<ap!y?$[!#<a0[!#<a%\!#<a~!#<a@!te$]!#::%F!#<a-!#:/:]!#<a+4!sf$!#<aA9!#<a6:!#<a>:O3S<^!#<a+^!#<a5;!#<a$?Q8K!#<a6<O2S<_!uM&H!#<a1<!um&`!uX:_O1S<a!#<a-b!#<a~!#<aY!uY$!tl$d!#<a'e!{mH!#<ac!tI$fO2S<g!w#$O!#<aI`Q<b!#<agcQ4ZQ<L!#<aC`!#<a>_!#<ape!#:4Jh!#<a,g!#9|6i!#<a~!#<aCd!#<a%j!#<aWk!#<a3f!#<a@l!#<a?_!#<a2_!#<a%m!#<a8_!#<a%n!#<a&mO2S<!+6W%!s<+!so%!#<a+pQ9?Q<nQ<o!sJ3!#<a$q!#<a%n!#<aLmQ<q!#<ac_Q<!%m0&<_!#<a9p!#<a~!#<a^d!#<aTj!#<ap<O2S<r!#<a0r!#<a%s!#<a~!#<a@!te$t!#::%]!#<a-!#:/:t!#<a+8!sf$!#<aA=!#<a6>!#<a>>O3S<u!#<a+u!#<a5?!#<a$BQ8J!#<a52UO2S<v!uM&_!#<a0!&;]$2S<w!uX:vO1S<x!#<a-y!#<a~!#<aX!uY%zO3S<{!#<a'|!{mH!#<ab!tI%}O2S<~!w#$f!#<aIwQ<y!#<agzQ4ZQ<!'+3C<w!#<a>v!#<ap|!#:4I=0!#<a,~!#9|5=1!#<a~!#<aC{!#<a$=2!#<aV=3!#<a3}!#<a?=4!#<a?v!#<a2v!#<a$=5!#<a8v!#<a$=6!#<#%=5O2S=!'od%!s<+!so%!#<a'=8Q9?Q=6Q=7!sJ39@O2S=9!#<a$=6!#<aK=5Q=9!#<acvQ<v!#<a&v!#<a8=8!#<a~!#<a^{!#<aS=2!#<ao2UO2S=:!#<a/=:!#<a$=;!#<a~!#<a?!te%<!#::%t!#<a-!#:/9=<!#<a+<!sf$!#<aA@!#<a6A!#<a>AO3S==!#<a'==!#<a5B!#<a$EQ8I!#<a%!&N1$!$Q$%zO2S=>!#<Y1;!s>&?!uP98WO1S=@!#<Y,=A!#<Y~!sH$\!#5]F!$Pu+!u6$BO3S=C!#<+[8_!vG&70!sw&D!#;yH=?Q=A!#;yf8ZQ4ZQ=B!#;yB=?!#;y=8WQ5iQ!&PW~!&PW/!wP%8[!#:/%E!#:/WF!#:/28^!#:/@G!#:/>8W!#:/18W!#:/%H!#:/78W!#:/%I!#:/&HO2S=!+wy%!s<+!so%!#:/+KQ9?Q=IQ=J!sJ3!#:/$L!#:/%I!#:/LHQ=L!#:/b8WQ8W!&>]&W!#:/9K!#:/~!#:/]8[!#:/TE!#:/p!xx$M!#:/0M!s=&N!#:/~!#:/3!&XE-!#4?$O!#7`,!#7U;!$NF+4!%'B$!#:#AC!#:#6D!#:#>DO3S=P!#:#+P!#:#5E!#:#$HQ4!#Ob0=>!#<C%v!#9|0!&bt$2S=Q!#<N9>O1S=R!#9|-S!#OW~!#OWI=C!#O>&=!#BJH!#O>\=DO2S=U!v[$}!#:8IQQ=S!#:8f=BQ4ZQ<z!#:8CQ!#:8==>!#O3o=T!#9UJV!#O3+=U!#9E6W!#O3~!#O3B=C!#<&%X!#<&WY!#<&2=D!#<&@Z!#<&>=>!#<&1=>!#<&%[!#<&7=>!#<&%\!#<&&[O2S=]!#4R%\!#;^+=>!#<&,^Q9?Q=\Q=]!sJ3!#<&$_!#<&%\!#<&L[Q=_!#<&b=>Q=!'ZE&=>!#<&9^!#<&~!#<&]!#Fy%!#<&OX!#<&o!#:C$`!#<&0`!#<&%a!#O3~!#O39=O!#9c$=<!#<#-!#9X:O!#<#'2U!uB$!#<#AF!#<#6G!#<#>GO3S=b!#<#+b!#<#5He!'/d,!s$;g02dY!t30!'8,$!t6$O2S=cQ7_Q29Q=cQ7c!s/'f!s/'j!s/'m!s/'q!s/'v!s/'z!s/'}!s/&82!s/'6!s/':!s/'>!s/'A!s/'D!s/'GQ2]Q=c!,N}BO3S=dO4S=eeQ=eg02ebp,2fxQ1Qg02fnS=fQ32!s%o6cO1S=gO1!s$SS=h!w5$7Q2_Q2]Q27O1O3S=iQ2]Q1pQ6i!sL%jQ6kQ7AQ=dp+02oQ5rQ5s!'1v$Q1y!+Ba-g02h;Q6HQ1|O1S=kQ29Q6iQ5}!&gj$!s4,!,5W'=l!s<&6f!sE,5d!sS/5e!s40f!s40g!s40h!s4+6F!s/'d!s/%g02iDS=mQ6eQ6F!tr$!'L0-1Q12Q!+'C0S=nO1O2S=oQ6Hg02jLS=p!'d[&=qO2S=r!t3&=o!tS,61!ta/62!s40!u|064!s405!s406!uA,!ty%1!s%o3rO1!s$US=sO1S=t!ti+=q!tr'!vs51Q1T!s_,u!vi%v!uJ7;!sK'w!uj/5|!ux3!w@$!t?=!s%1!+_P5=xO1O2!u1'mQ=vQ=q!s7+6HQ=p!t^$!xP&y!tN3!y='3q!sy,z!w{0A!s40B!s40C!s40DO1Q2]!|q%3!s$aS={Q29g02jjS=|g02l0S=}!'/H%5iQ=r!';b$=|Q!s=%2;!s=$o!s=3UQ5!tk%@O1!sB28<!sB'?!sB58!sB'>!sB54!sB'=!sB50!sB'<!sB44p!sB';!sB47x!sB':!sB5t!sB'9!sB5o!sB'8!t>5!sz+7!s^5h!sB&5j!s^5:!sB'i!s^5a!w,$lO4Q2]Q=|!,a/C=~Q=gQ!'@T$!'L2'!'Ky'7?Q!'Aa4!zU%6n!zK$>0!'A;4!#6h%Q!sB8:!s=85d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9~!s=860!s=9!us962!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9!w{96;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=%!'I2,!s$`!t-$\Q7^!s/'b!s/'e!s/'i!s/'l!s/'p!s/'u!s/'y!s/'|!s/&81!s/'5!s/'9!s/'=!s/'@!s/'C!s/'FQ2]Q7\!~pD>1O3Q2]!#G8%7\O2O1Q>1!s9&!s%%6iQ1fO2Q5_O2Q6iO2O1O9S>2Q6LQ4bQ2cg02m6S>3Q4L!'z%$2S>4Q2eQ!s9,Q!sU$O4S>5O2Q1?Q>4g02n?Q1QQ=fQ=hQ4cQ=iQ=jg02o@Q1y!#DA%3^Q1fQ5rO2Q=dO5Q!'{4&8Q>5O3dQ4dg030LS>6Q16f0O1Q16f1!+34$1?Q16f2O1f1f0O!-+@$fQ5Af3f2O2!s/%1O2O3S>7!#N'$!sI,!+YK$!s/$0O2!sc&6f3O1!sA$!+`R%S>8Q>7!sB&4O1!t$$!sB&g030jf2!tJ%f0n20!#L/&12!s-%0i2M2b!#NY$Mi2N2b!+[,$N!s+$BS>9Q!uM4>!#Oq$M!s+$!'WW$BS>:f0Q1<Q1zQ1GQ1yO1S>!%N[&1y!w7%!uM$!sK%!uO$Q1<Q>;O2O3d!'-h%=f4f3!u#&!,OM-Pg031NS><!'Sc$30!'VI->=g032SQ>2O1S>>!w-%PQ26!#PI%!,zG$33Wg034_Q6kg035gO2Q>>O2O2Q2_O3S>?Q!'~I&!w?%S>@!'~U$3!s5$!+da1!t`$6jS>A!#O?+>=Q>2O4!+f@330!+f@2!sA%f0Q!'yG$!u7$7n!u7&BO2O1g0390S>CQ>=!s`%g03:7!sH&DO3!so$!#RJ$!#S_%2O2!vO/Q!vJ+1!vJ0EQ!v@0!um+!ud+3!ud8Q!u_0E!u_:1!u_CEQ!uU%Q>CQ>E!su'!uF9!+j=H3!+xu1S>F!+j@83!+xxI35!xl%G!+jCR!w=23!w=0H!w==!t84!w43H!w4/>F!vt5H!vt/H!vt;!tl04!tl0IQ>>f1!tl5!v2+6!y'FI!y':4!y':1!u5'I!u5/I!u59!x{J!+|j1S>J!x{:7!x{J9!x{%K!x{S!w/+6!'a=->>f3!w+51@f!v~$Q!t54!w%2!sx%7!x%0L!y30J!v|+4!v|'L!v|/L!v|;!t`4!%qA$!u{%:!xlE!ti%8!ti0M!y#:8!y#:5!u%'M!u%/M!u%7!x}J!,$a1S>N!x}:;!x}J!,$dW!vx29!vx-<!vxK;!vx0O!xc0N!v`+8!v`'O!v`/O!v`9!t57<!t50P!x/:<!x/:9!tM'P!tM/P!tM5!x,J!,'`1S>Q!x,:!,'cI3!,'cW!vD5>!~20!wP-!u4+f<Q!+9I,3?!vu0R!v</R!v<7!v#3!,_E1S>S!t7+!+>-$|O1S>Tg03;:S>UQ!s%L!s{&8rg03<<S>VQ5i!#C&&@!tH&!-7Y'3O1!-7Q$>W!vM&3Q9hQ!s[72<!sH+:0!sH9?!sH,G!sH9D!sH,^!sH9G!sH,u!sH9!'qY&3Q;=!sH9L!sH,T!sH9O!sH,k!sH9R!sH+<3!sH9V!sH,J!sH9X!sH,a!sH9Z!sH,x!sH9\!sH+=@!sH&!,BR%=nO2S>XO2S>YO3Q=R!sE%g03=9S>ZQ>XQ!#fv&2S>[O2S>\!zO+S>]!#w,+!{P%!z?2!{P+@!{P0^Q=k!{P+^!z'&=~!{P>A!#3a9>Q>TQ!{@X!vH6AQ!{$CA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$DA!{$3!zi'!zI,!#7a$ef0O1Q>]Q>9Q!#Q/'}Q>T!#Q#&|!#Q#2}!#Q#+TO!#Q#-!#=-&!sM%|Q!+a0%<!sj$dO3Q>TO3Q!+NH$>T!sQ$!zr3C!zr:@f0!zqlC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqDC!zqG012?f1Q1}f0O6!yV5B!yV:?!{:$!yWjB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWDB!yWF+03>Q1Og03=WS>_!+mq]!s['2dsQ8o!t]6D!y=&S>`O2S>af0!$BTH!$4,>6]Q4ZQ!'s&'!$A?D3dQ6_Q9^O2!$3@$!+[+7S>bQ3d!,|m+MO2S>cQ8oO2eQ6YQ5_!uR$!$U>&8o!'d,'S>!,^0$!#I\%B!uXe!'o#%\!uXO9_f0!uW@!sK$9!tx&eQ3^Q1qQ>aO2g03>gS>eQ5iQ>`O2O6OC!-a'N!#300aO3S>fQ>f!+=3$<Q!yw`!#44AE!#44,S>!,dy$Q9f!sP8!#4<$S>hO2S>i!zGm!'Wu'!zGLy!zGBjQ3dQ>cQ9f!z:99!'kA+S>k!z:sq!z:Vz!z:Gt!z:3iO2Q!z5&h!z5XQ>gQ9hQ>iO3S>lQ>l!z2k!z5BF!#;CCF!#;C,S>!#5x%9}!sP9?!zW%nO2S>o!zWm!'Ik'!zWK:A!zWBp!zW'}!zW:}!zW-q!zWr!'ED%!zWP:B!zWF:<!zW3o!zW,n!zWZmQ:0Q>oO3S>rQ>r!zWn!zZBG!zZDG!#BwCG!#Bw,S>s!z|%:E!sP9!+SW$>tO2S>u!z|nJ!z|SX!z|Bv!z|&:E!z|9:E!z|-w!z|sP!z|VY!z|GS!z|3u!z|,t!z|ZsQ:GQ>uO3S>xQ>x!z|q!{#BH!{#DH!{#DH!#JxCH!#Jx,S>y!{I&\!sP9!+X[$>zO2S>{!{Ina!{ISo!{IB|!{I'\!{I:\!{I-}!{Isg!{IVp!{IGj!{I3{!{I,z!{IZyQ:^Q>{O3S>~Q>~!{It!{LBI!{LDI!{LDI!{LDI!#SFCI!#SF,S?!/'C$Q:s!sP9J!{n$?1O2S?2!{nnx!{nR;7!{nA?3!{n's!{n:s!{n,?4!{ns~!{nU;8!{nF;2!{n2?2!{n+?1!{nY?0Q:uQ?!xl$5Q?5!{nw!{qBJ!{qDJ!{qDJ!{qDJ!{qDJ!#\9CJ!#\9,S?6!|;%;;!sP9L!|;%7O2S?8!|;m!&mU'!|;LN!|;B9!|;&;;!|;9;;!|;-:!|;r!&i-%!|;QO!|;GI!|;38!|;,7!|;Z6Q;=Q?8O3S?;Q?;!|;z!|>BK!|>DK!|>DK!|>DK!|>DK!|>DK!#eQCK!#eQ,S?<!|`&R!sP9O!|`%=O2S?>!|`nW!|`Se!|`B?!|`'R!|`:R!|`-@!|`s]!|`Vf!|`G`!|`3>!|`,=!|`Z<Q;TQ?>O3S?AQ?A!|`}!|cBL!|cDL!|cDL!|cDL!|cDL!|cDL!|cDL!#o6CL!#o6,S?B!},&i!sP9RO!},$CO2S?D!},nn!},S|!},BE!},'i!},:i!},-F!},st!},V}!},Gw!},3D!},,C!},ZBQ;kQ?DO3S?GQ?G!},~!}0DM!}0DM!}0DM!}0DM!}0DM!}0DM!}0DM!}0DM!#y@CM!#y@,S?H!}R%<1!sP9VO!}R$IO2S?J!}Rm!&Ji'!}RK<D!}RBK!}R&<1!}R9<1!}R-L!}Rr!&FB%!}RP<E!}RF<?!}R3J!}R,I!}RZHQ<3Q?JO3S?MQ?M!}R~!}R$!}UBN!}UDN!}UDN!}UDN!}UDN!}UDN!}UDN!}UDN!}UDN!$'oCN!$'o,S?N!}w&H!sP9XO!}w$OO2S?P!}wnM!}wS[!}wBQ!}w'H!}w:H!}w-R!}wsS!}wV\!}wGV!}w3P!}w,O!}wZNQ<JQ?PO3S?SQ?S!}w~!}w'!}zBO!}zDO!}zDO!}zDO!}zDO!}zDO!}zDO!}zDO!}zDO!}zDO!$6kCO!$6k,S?T!~D&_!sP9ZO!~D$UO2S?V!~Dnd!~DSr!~DBW!~D'_!~D:_!~D-X!~Dsj!~DVs!~DGm!~D3V!~D,U!~DZTQ<aQ?VO3S?YQ?Y!~D~!~D-!~GBP!~GDP!~GDP!~GDP!~GDP!~GDP!~GDP!~GDP!~GDP!~GDP!~GDP!$B4CP!$B4,S?!-Mc$Q<v!sP9\O!~i$[O2S?\!~in{!~iR=:!~iB]!~i'v!~i:v!~i-^!~ir!&#C%!~iP=;!~iF=5!~i3\!~i,[!~iZZQ<xQ?\O3S?_Q?_!~i~!~i1!~lBQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!~lDQ!$MzCQ!$Mz,S?`!#36$8WQ>Y!$LMm[!~nSM!~nBa!~n&8W!~n98W!~n-b!~nsE!~nVN!~nGH!~n2>YO2S?c!$,5&XO2S?d!~tX`!$SF&S?eQ?e!~t~!~t4!~wBR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!~wDR!$Ys5S?!$Rh$Q=>Q>!#>om!%sC'!#3#K`!#3#Ag!#3#%=>!#3#8=>!#3#,h!#3#rX!#3#Ua!#3#F[!#3#2\O2S?i!#3#&[O2S?j!#3#Wf!$_?&S?kQ?k!#3#%g03@7S?l!%#xFU!-|:F3U!%#uIW!%#uQfPQ?l!tl>T!$go9QQ!0={'!t}7T!t}0!0<}5Q!%k0$!u:/1@fS!%-F,V!u@J!#6ML!#6PAS!$c-&?mO2S?nO3S?o!#6Y8S!$\8&?pO2S?qO3S?r!#6b8S!$U2&?sO2S?tO3S?u!#6k8S!$M_&?vO2S?wO3S?x!#6t8S!$Eg&?yO2S?zO3S?{!#6}8S!$=J'|O2S?}O3S?~!#7-8S!$4`&@0O2S@1O3S@2!#778S!$'Q&@3O2S@4O3S@5!#7@8S!#yu&@6O2S@7O3S@8!#7I8S!#ot&@9O2S@:O3S@;!#7R8S!#eN&@<O2S@=O3S@>!#7[8S!#Z[&@?O2S@@O3S@A!#7d8S!#OC&@BO2S@CO3S@D!#7m'@E!~L+@FQ6!|=6S!|=:PQ1}Q@F!|>-!#3oN@FQ@F!#3a%S@G!|w%Q@F!t@$O2S@H!s9$!0G7+Q@FO3S@I!}4;PO4S@J!}76R!}7-U!}75S@KQ2bQ!0?5&!t5&LO2S@MO2S@NO2S@OO2S@PO2f@Q6PQ@GQ@Pf0!s1$HQ@OQ6Pg03@QS@QQ1QQ@F!,\x%?mO5Q1PQ!s=+!,:J$?pO5S@R!s@1}!s@$sO5S@S!s@0!+g`$?vO5S@T!s@1\!s@$yO5S@U!s@1s!s@$|O5S@V!s@0!+#U$@0O5S@W!s@1R!s@$3O5S@X!s@1i!s@$6O5S@Y!s@0!'?J$@9O5S@Z!s@1H!s@$<O5S@[!s@1_!s@$?O5S@\!s=-v!s=$BO5S@]O2S@^O2S@_O2S@`O2S@aO2S@bO2S@cO2S@dO2S@eO2S@fO2S@gO2g03ASS@h!sv$E!wH+!#@-$Q!s>&D!s>,8WQ>Y!s>'A!s>,<vQ@C!s>'>!s>-_Q@@!s>';!s>-HQ@=!s>'8!s>-1Q@:!s>'5!s>,;iQ@7!s>'2!s>-RQ@4!s>&?~!s>-;Q@1!s>'{!s>,:sQ?}!s>'x!s>-\Q?z!s>'u!s>-EQ?w!s>'r!s>,9}Q?t!s>'o!s>-fQ?qg03BaS@i!#9Z&!sF-!#AQc8vQ6!$uFO!%-$$9^Q9^!}y$!#AU;!ti%8}Q8~!,ry+p+01SO3S@j!#DM/@k!sU&91Q92!,ph+!sU+l!#BX29!'{s$eS@mO8Q@kQ@!v''9oQ9pQ!t/3n!#EJ2>k!&3N%!#E9,9rQ9sQ!t;6t!t;'o!#[_&qO2S@p!#[b&pO2S@qO6S@r!t60!-|@$99Q9!|/$s!tG&8o!#?L'!#F\Gg03D=S@t!x69!xM?!$x;$!$sL,!sS@qQ!${B-!x|G!uW&!$s~$!s1$zQ9^!uT%!y1=4rQ!v&%9t!v&&eQ@pQ@qO6O=!x;0:7Q:8!x;4u!x;4q!x;5::Q:;!x;6:<!x;'v!x;'tO2S@w!x;'sO2S@xO6S@y!x;:}O2S@z!tG&!x;SQ!x6]!$q',!sS?!$o3$!x6Y:A!x6%:B!x6Jz!vr&!x6+wQ@x!x65NQ:O!x64{!x64w!x66QQ:R!x67S!x6'|!x6'wO2S@}!x6'vO2S@~O6SA0!x69:EO2SA1!tG&!x6~!x64J!x6IP!x6^X!x6&Y!x6I!u}%:S!x6,}Q@~!x65eQ:f!x63A2!x64}!x66hQ:i!x67j!x6&A3!x6'zO2SA4!x6'yO2SA5O6SA6!x6:\O2SA7!tG&!x6~!x64a!x6Ig!x6^o!x6&p!x6J7!vr&!x6'A4QA5!x65|Q:}!x648!x63?4!x65;0Q;1!x66;2!x6'9!x6'}O2SA:!x6'|O2SA;O6SA<!x6:sO2SA=!tG&!x6~!x64x!x6I~!x6];7!x6%;8!x6J=!vr&!x6+:QA;!x64;DQ;E!x64>!x64:!x66GQ;H!x67I!x6'?!x6&@1O2SA@!x6&@0O2SAAO6SAB!x69;;O2SAC!tG&!x6~!x63!$cE,!sS?!$aM$!x6ZN!x6&O!x6JC!vr&!x6+@QAA!x65[Q;\!x64D!x64@!x66^Q;_!x67`!x6'E!x6'4O2SAF!x6'3O2SAGO6SAH!x6:RO2SAI!tG&!x6~!x64W!x6I]!x6^e!x6&f!x6JI!vr&!x6+FQAG!x65rQ;s!x64J!x64F!x66uQ;v!x67w!x6'K!x6'7O2SAL!x6'6O2SAMO6SAN!x6:iO2SAO!tG&!x6~!x64n!x6It!x6^|!x6&}!x6JO!vr&!x6+LQAM!x64<:Q<;!x64P!x64L!x65<=Q<>!x66<?!x6'Q!x6':O2SAR!x6'9O2SASO6SAT!x69<1O2SAU!tG&!x6~!x63!$T`,!sS?!$Rh$!x6Y<D!&j\%E!x6J!&gU$?!x6,RQAS!x65QQ<R!x64V!x64R!x66TQ<U!x67V!x6'W!x6'=O2SAX!x6'<O2SAYO6SAZ!x6:HO2SA[!tG&!x6~!x64M!x6IS!x6^[!x6&\!x6J[!vr&!x6+XQAY!x65hQ<i!x64\!x64X!x66kQ<l!x67m!x6']!x6'@O2SA^!x6'?O2SA_O6SA`!x6:_O2SAa!tG&!x6~!x64d!x6Ij!x6^r!x6&s!x6Ja!vr&!x6+^QA_!x64=0Q=1!x64b!x64^!x65=3Q=4!x66=5!x6'c!x6'CO2SAd!x6'BO2SAeO6SAf!x6:vO2SAg!tG&!x6~!x64{!x6H!$@>$!x6Y=:!&gO%;!x6Jg!vr&!x6+dQAe!x648]Q8`!x64h!x64b!x66FQ=G!x67H!x6'iQ?cQ?dO6SAj!wx98WO2SAk!t1&!wx~!wx3!$;@,!wx@E!wx^M!wx&N!wxJk!v\&!wx'!v[&!}03VQ=W!wx4l!wx4h!wx6YQ=Z!wx7[!wx'mQ?iQ?jO6SAn!wx9=>O2SAo!t1&!wx~!wx3!$49,!wx@X!wx^`!wx&a!wxJo!v\&!wx+!v[%O=Q6PQ@RQ@g!#tI&E!#zL'!#vA2!s>+!#vA1!s>+!#vA1!s>,!#vA0!s>,!#vA0!s>,!#vA0!s>+!#vA1!s>,!#vA0!s>,!#vA0!s>+!#vA1!s>,!#vA0!s>,!#vA0!s>+!#vA%iQ?oQ!-1c$!s>%!yuG!y^AkQ6!%dxO!#uy%yQ9y!#uy@@nQ@oO8!s-%Q@uQ!#n08t!#n0$A!%]x$qQ9f!|L~!|L+qQ!#n0R!vA+!|LNz!#n0/y!|LG!u}$:<!u}&!#n0/!vf%{Q!#l`8t!#l`%q!vf$w!vf~!vf5!#l`N!vfZ!#l`,!vfH!u}$:S!vf,!#l`+!vf$A2Q!#k88t!#k8%!s4$>}!vf~!vf5!#k8N!vfZ!#k8,!vfH!s_$:j!vf+!#k8,!vf%8Q!#ih8t!#ih%sQ3dQ?4!vf~!vf5!#ihN!vfY!#ih-!vfH!u}$;2!vf,!#ih+!vf%>Q!#h@8t!#h@%t!vf$:!vf~!vf4!#h@O!vfZ!#h@,!vfH!u}$;I!vf,!#h@+!vf%DQ!#fp8t!#fp%u!vf$@!vf~!vf5!#fpN!vfZ!#fp,!vfH!u}$;`!vf,!#fp+!vf%JQ!#eH8t!#eH%v!vf$F!vf~!vf5!#eHN!vfZ!#eH,!vfH!u}$;w!vf,!#eH+!vf%PQ!#cx8t!#cx%w!vf$L!vf~!vf4!#cxO!vfY!#cx-!vfH!u}$<?!vf,!#cx+!vf%VQ!#bP8t!#bP%x!vf$R!vf~!vf5!#bPN!vfZ!#bP,!vfH!u}$<V!vf,!#bP+!vf%\Q!#a$8t!#a$%y!vf$X!vf~!vf5!#a$N!vfZ!#a$,!vfH!u}$<m!vf,!#a$+!vf%bQ!#_X8t!#_X%z!vf$^!vf~!vf5!#_XN!vfY!#_X-!vfH!u}$=5!vf,!#_X+!vf%hQ!#^F8t!#^F%{!vf$b!vf~!vf4!#^FO!vfZ!#^F,!vfH!u}$=H!vf+!#^F,!vf%lQ!#]48t!#]4%|!vf$h!vf~!vf4!#]4O!vfZ!#]4,!vfH!u}$=[!vf,!#]4/SQ@f!#]4,!$X@%!#]43!s>'!#]42!s>'!#]42!s>+!#]41!s>+!#]41!s>+!#]41!s>'!#]42!s>+!#]41!s>+!#]41!s>'!#]42!s>+!#]41!s>+!#]4$iQ?rQ!-Qv$!s>%!#\tc:3Q6!&;=O!#\t$:AQ:A!#\tAuQ@vO8!s-%!#Y4;:<!#Y4%}Q!#Y4%}!|4~!|4'!#\G$!#Y4O!vA+!|4M:B!#Y4-:A!|4G!u}$:S!u}&!#Y4/!vf$!#Y4::<!#Y4%~Q!#Y4%!vf~!vf3!#Y4N!vfZ!#Y4+!vfI!u}$:j!vf+!#Y4,!vf%!#Y49:<!#Y4$B0Q!#Y4%!vf~!vf3!#Y4N!vfY!#Y4,!vfH!u}%;2!vf,!#Y4+!vf%!#Y49:<!#Y4$B1Q!#Y4%!vf~!vf2!#Y4O!vfZ!#Y4+!vfI!u}$;I!vf,!#Y4+!vf%!#Y49:<!#Y4$B!t=$?@!vf~!vf5!#Y4N!vfZ!#Y4+!vfI!sT%`!vf,!#Y4+!vf%!#Y49:<!#Y4$B3Q!#Y4%!vf~!vf3!#Y4N!vfZ!#Y4+!vfI!u}$;w!vf,!#Y4+!vf%!#Y49:<!#Y4$B4Q!#Y4%!vf~!vf2!#Y4O!vfY!#Y4,!vfI!u}$<?!vf,!#Y4+!vf%!#Y49:<!#Y4$B5Q!#Y4%!vf~!vf3!#Y4N!vfZ!#Y4+!vfI!u}$<V!vf,!#Y4+!vf%!#Y49:<!#Y4$B6Q!#Y4%!vf~!vf3!#Y4N!vfZ!#Y4+!vfI!u}$<m!vf,!#Y4+!vf%!#Y49:<!#Y4$B7Q!#Y4%!vf~!vf3!#Y4N!vfY!#Y4,!vfI!u}$=5!vf,!#Y4+!vf%!#Y49:<!#Y4$B8Q!#Y4%!vf~!vf2!#Y4O!vfZ!#Y4+!vfI!u}$=H!vf+!#Y4,!vf%!#Y49:<!#Y4$B9Q!#Y4%!vf~!vf2!#Y4O!vfZ!#Y4+!vfI!u}$=[!vf,!#Y4/TQ@e!#Y4+!%24&!#Y42!s>+!#Y41!s>+!#Y41!s>,!#Y40!s>,!#Y40!s>,!#Y40!s>+!#Y41!s>,!#Y40!s>,!#Y40!s>+!#Y41!s>,!#Y4$iQ?uQ:!u~-!#XtdJQ6!&e5O!#Xt%XQ:X!#XtA{Q@|O8!s-%!#U4<S!#U4$B:Q!#U4$:E!{t~!{t+!#XG$!#U4OJ!{tUY!#U4/X!{tG!u}$:j!u}&!#U4/!vf%!#U4:S!#U4%;Q!#U4$!vf~!vf4!#U4O!vfX!#U4-!vfH!$ux&!vf+!#U4+!vf%!#U4:S!#U4%<!vf$:!vf~!vf4!#U4P!vfY!#U4,!vfH!u}$;I!vf,!#U4+!vf%!#U4:S!#U4%!$yT$@!vf~!vf5!#U4O!vfY!#U4,!vfH!$yT$`!vf,!#U4+!vf%!#U4:S!#U4%>!vf$F!vf~!vf5!#U4O!vfY!#U4,!vfH!u}$;w!vf,!#U4+!vf%!#U4:S!#U4%?!vf$L!vf~!vf4!#U4P!vfX!#U4-!vfH!u}$<?!vf,!#U4+!vf%!#U4:S!#U4%@!vf$R!vf~!vf5!#U4O!vfY!#U4,!vfH!u}$<V!vf,!#U4+!vf%!#U4:S!#U4%A!vf$X!vf~!vf5!#U4O!vfY!#U4,!vfH!u}$<m!vf,!#U4+!vf%!#U4:S!#U4%B!vf$^!vf~!vf5!#U4O!vfX!#U4-!vfH!u}$=5!vf,!#U4+!vf%!#U4:S!#U4%!%2d$b!vf~!vf4!#U4P!vfY!#U4,!vfH!u}$=H!vf+!#U4,!vf%!#U4:S!#U4%D!vf$h!vf~!vf4!#U4P!vfY!#U4,!vfH!u}$=[!vf,!#U4/UQ@d!#U4,!%`$%!#U43!s>'!#U42!s>'!#U42!s>+!#U41!s>+!#U41!s>+!#U41!s>'!#U42!s>+!#U41!s>+!#U41!s>'!#U4%iQ?xQ!/-D$!s>%!#TtdaQ6!'2`O!#Tt%oQ:o!#Tt@A2QA3O8!s-%!#Q4<j!#Q4%EQ!#Q4%\!{\~!{\+!#TG$!#Q4Oa!{\Up!#Q4/o!{\G!u}$;2!u}&!#Q4-!vf&!#Q4:j!#Q4%FQ!#Q4%!vf~!vf2!#Q4P!vfY!#Q4,!vfH!u}$;I!vf,!#Q4'!vf&!#Q4:j!#Q4%GQ!#Q4%!vf~!vf3!#Q4O!vfY!#Q4,!vfH!u}$;`!vf,!#Q4'!vf&!#Q4:j!#Q4%HQ!#Q4%!vf~!vf3!#Q4O!vfY!#Q4,!vfH!u}$;w!vf,!#Q4'!vf&!#Q4:j!#Q4%!%Hj$L!vf~!vf4!#Q4P!vfX!#Q4-!vfH!u}$<?!vf,!#Q4'!vf&!#Q4:j!#Q4%JQ!#Q4%!vf~!vf3!#Q4O!vfY!#Q4,!vfH!u}$<V!vf,!#Q4'!vf&!#Q4:j!#Q4%KQ!#Q4%!vf~!vf3!#Q4O!vfY!#Q4,!vfH!u}$<m!vf,!#Q4'!vf&!#Q4:j!#Q4%LQ!#Q4%!vf~!vf3!#Q4O!vfX!#Q4-!vfH!u}$=5!vf,!#Q4'!vf&!#Q4:j!#Q4%MQ!#Q4%!vf~!vf2!#Q4P!vfY!#Q4,!vfH!u}$=H!vf+!#Q4+!vf&!#Q4:j!#Q4%NQ!#Q4%!vf~!vf2!#Q4P!vfY!#Q4,!vfH!u}$=[!vf,!#Q4/VQ@c!#Q4,!&1t%!#Q43!s>'!#Q42!s>'!#Q42!s>+!#Q41!s>+!#Q41!s>+!#Q41!s>'!#Q42!s>+!#Q41!s>+!#Q4$iQ?{Q!/BW$!s>%!#PtdxQ6!'SfO!#Pt$;7Q;7!#PtA8QA9O8!s-%!#M4;;2!#M4%!%^X$:Q:s!{D~!{D+~Q!#M4Sx!{DT;8!#M4-;7!{DG!%^X$I!u}&!#M4/!vf%!#M49;2!#M4%PQ!#M4%!vf~!vf3!#M4O!vfY!#M4+!vfI!u}$;`!vf,!#M4+!vf%!#M49;2!#M4%QQ!#M4%!vf~!vf3!#M4O!vfY!#M4+!vfI!u}$;w!vf,!#M4+!vf%!#M49;2!#M4%RQ!#M4%!vf~!vf2!#M4P!vfX!#M4,!vfI!u}$<?!vf,!#M4+!vf%!#M49;2!#M4%SQ!#M4%!vf~!vf3!#M4O!vfY!#M4+!vfI!u}$<V!vf,!#M4+!vf%!#M49;2!#M4%TQ!#M4%!vf~!vf3!#M4O!vfY!#M4+!vfI!u}$<m!vf,!#M4+!vf%!#M49;2!#M4%!%oh$^!vf~!vf5!#M4O!vfX!#M4,!vfI!u}$=5!vf,!#M4+!vf%!#M49;2!#M4%VQ!#M4%!vf~!vf2!#M4P!vfY!#M4+!vfI!u}$=H!vf+!#M4,!vf%!#M49;2!#M4%WQ!#M4%!vf~!vf2!#M4P!vfY!#M4+!vfI!u}$=[!vf,!#M4/WQ@b!#M4+!&Wh&!#M42!s>+!#M41!s>+!#M41!s>,!#M40!s>,!#M40!s>,!#M40!s>+!#M41!s>,!#M4$iQ?~Q;!t--!#Ltc;@Q6!'pGO!#Lt%NQ;N!#LtA>QA?O8!s-%!#I4<I!#I4%X!{+$@Q;;!{+~!{+'!#LG$!#I4O!vA+!{+NO!#I4/N!{+G!u}$;`!u}&!#I4/!vf%!#I4:I!#I4%Y!vf$F!vf~!vf5!#I4N!vfZ!#I4,!vfH!u}$;w!vf,!#I4+!vf%!#I4:I!#I4%Z!vf$L!vf~!vf4!#I4O!vfY!#I4-!vfH!u}$<?!vf,!#I4+!vf%!#I4:I!#I4%!&,>&!vf~!vf4!#I4N!vfZ!#I4,!vfH!&,>&!vf+!#I4+!vf%!#I4:I!#I4%\!vf$X!vf~!vf5!#I4N!vfZ!#I4,!vfH!u}$<m!vf,!#I4+!vf%!#I4:I!#I4%]!vf$^!vf~!vf5!#I4N!vfY!#I4-!vfH!u}$=5!vf,!#I4+!vf%!#I4:I!#I4%^!vf$b!vf~!vf4!#I4O!vfZ!#I4,!vfH!u}$=H!vf+!#I4,!vf%!#I4:I!#I4%!&%,&!vf~!vf3!#I4O!vfZ!#I4,!vfH!u}$=[!vf,!#I4/XQ@a!#I4,!&y\%!#I43!s>'!#I42!s>'!#I42!s>+!#I41!s>+!#I41!s>+!#I41!s>'!#I4%iQ@2Q!/^}$!s>%!#HtdWQ6!+0[O!#Ht%eQ;e!#HtADQAEO8!s-%!#E4<`!#E4%`Q!#E4%R!zl~!zl+]!#E4TW!zlUf!#E4/e!zlG!u}$;w!u}&!#E4/!vf%!#E4:`!#E4%!&BT$L!vf~!vf4!#E4P!vfX!#E4-!vfH!&BT$?!vf,!#E4+!vf%!#E4:`!#E4%bQ!#E4%!vf~!vf3!#E4O!vfY!#E4,!vfH!u}$<V!vf,!#E4+!vf%!#E4:`!#E4%cQ!#E4%!vf~!vf3!#E4O!vfY!#E4,!vfH!u}$<m!vf,!#E4+!vf%!#E4:`!#E4%dQ!#E4%!vf~!vf3!#E4O!vfX!#E4-!vfH!u}$=5!vf,!#E4+!vf%!#E4:`!#E4%eQ!#E4%!vf~!vf2!#E4P!vfY!#E4,!vfH!u}$=H!vf+!#E4,!vf%!#E4:`!#E4%fQ!#E4%!vf~!vf2!#E4P!vfY!#E4,!vfH!'R1$[!vf,!#E4/YQ@`!#E4,!'?P%!#E43!s>'!#E42!s>'!#E42!s>+!#E41!s>+!#E41!s>+!#E4$iQ@5Q!/g8$!s>%!#DtdnQ6!+DJO!#Dt%|Q;|!#DtAJQAKO8!s-%!#A4<w!#A4%!&WR$LQ;i!zT~!zT+t!#A4Tn!zTU}!#A4/|!zTG!/5I$?!u}&!#A4/!vf%!#A4:w!#A4%hQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}$<V!vf,!#A4+!vf%!#A4:w!#A4%iQ!#A4%!vf~!vf3!#A4O!vfY!#A4,!vfH!u}$<m!vf,!#A4+!vf%!#A4:w!#A4%jQ!#A4%!vf~!vf3!#A4O!vfX!#A4-!vfH!u}$=5!vf,!#A4+!vf%!#A4:w!#A4%!&aP&!vf~!vf3!#A4P!vfY!#A4,!vfH!&aP&!vf'!#A4,!vf%!#A4:w!#A4%lQ!#A4%!vf~!vf2!#A4P!vfY!#A4,!vfH!u}$=[!vf,!#A4/ZQ@_!#A4+!'YD&!#A42!s>+!#A41!s>+!#A41!s>,!#A40!s>,!#A4$iQ@8Q!/kK$!s>%!#@tc<6Q6!+SlO!#@t$<DQ<D!#@tAPQAQO8!s-%!#=4;<?!#=4%m!z<$RQ<1!z<~!z<'!#@G$!#=4O!vA+!z<M<E!#=4-<D!z<G!u}$<V!u}&!#=4/!vf%!#=49<?!#=4%n!vf$X!vf~!vf5!#=4N!vfZ!#=4+!vfI!u}$<m!vf,!#=4+!vf%!#=49<?!#=4%!&n|$^!vf~!vf5!#=4N!vfY!#=4,!vfI!&n|$5!vf,!#=4+!vf%!#=49<?!#=4%p!vf$b!vf~!vf4!#=4O!vfZ!#=4+!vfI!u}$=H!vf+!#=4,!vf%!#=49<?!#=4%q!vf$h!vf~!vf4!#=4O!vfZ!#=4+!vfI!u}$=[!vf,!#=4/[Q@^!#=4,!'o8%!#=43!s>'!#=42!s>'!#=42!s>+!#=4$iQ@;Q!/k^$!s>%!#<tdMQ6!+^iO!#<t%[Q<[!#<tAVQAWO8!s-%!#94<V!#94%!s4$?XQ<H!y|~!y|+S!#94TM!y|U\!#94/[!y|G!s_%m!u}&!#94/!vf%!#94:V!#94%!&lT$^!vf~!vf5!#94O!vfX!#94-!vfH!u}$=5!vf,!#94+!vf%!#94:V!#94%!&lT$b!vf~!vf4!#94P!vfY!#94,!vfH!u}$=H!vf+!#94,!vf%!#94:V!#94%!&lT$h!vf~!vf4!#94P!vfY!#94,!vfH!u}$=[!vf,!#94/\Q@]!#94,!vi$@?!#943!s>'!#942!s>'!#94%iQ@>Q!/gq$!s>%!#8tddQ6!+eAO!#8t%rQ<r!#8tA\QA]O8!s-%!#54<m!#54%v!#54&_!yd~!yd+j!#54Td!ydUs!#54/r!ydGv!#54&_!#543!vf%!#54:m!#54%w!#54&!vf~!vf2!#54P!vfY!#54,!vfHw!#54&_!#543!vf%!#54:m!#54%x!#54&!vf~!vf2!#54P!vfY!#54,!vfHx!#54&_!#542!#5'+!+6r%!#5'3!s>'!#5'%iQ@AQ!/_{$!s>%!#4kd{Q6!+gCO!#4k$=:Q=:!#4kAbQAcO8!s-%!}'<=5!}'&y!}''v!yC~!yC'!'NL%!}'P{!yCT=;!}'/=:!yCGy!}''v!}'4!vf%!}':=5!}'&z!}''!vf~!vf2!}'Q!vfY!}',!vfIz!}''v!}'2!/9k:Q@HeQ6PQ@IQ@N!s/$!+Dq'WQ!+`w$5!s:,!/Id$>[O5!}{,!sN'!}{'iQ@DQ!/WW$!s>%!}cd8[Q6!+f8O!}c&MQ=M!}cBhQAiO8!s-%!y{=H!y{&!&uD$h!}q$!y{~!y{&E!y{T!vA+!y{NN!y{0M!y{G!&uD$[!u}&!#8$/iQ@EQ!/H@$!y?$!xke=CQ6!+_|O!xk&`Q=!3mUAAlQAmO8O4Q@I!{j%JQ@!0id$!+Ny&!+~T$SB|!3s?,SB}Q1!sJ1:O2SB~Q1GQ2hO1SC0O3SC1!sL3?O2SC!5~z2SC3!sN3DO2SC4Q1GQ=tO1SC5O3SC6!sL3GO2SC7Q1G!/;Wt!s%5=s!/972!s$OSC!3d<%SC9O1SC:O3SC;!uG3JO2SC<Q1G!-Wr'uO2SC=O1SC>O3SC?!sX3LO2SC@!vG$wO1SCAO3SCB!sL3OO2SCCQ1GQ5|O1SCDO3SCE!sL3RO2SCF!vm'!/;<$CGO3SCH!sQ3VO2SCI!tw/xO2O1SCJO3SCK!sU3XO2SCLQ1GQ>ZQC=!-Yv+O1SCMO3SCN!sY3ZO2SCO!xJ-2Q!va,PO1SCQO3SCR!s[0\O2SCS!v+$zO1SCTO3SCUO2SC!u#$WO2SC!tZ$YO2SC!t1$[O2SC!s^$]O2SC^O2SC_O2g03DaSC`Q1=Q!{a$!-[>+S!-[>-Cag03E?SCbQ={!+p#&1!|9+fLQ2<O!0e7$=!|O,2SCcO6QB}Q!3{>+1S!3{=0!||,!~6$?QCc!ub'!sT+!sI+eQ1@f!+}H$f0O6i2O1A!~A$OQ6PQC1QC_Q!uC&~!uC&CaQ!u'&:!u'&C0fLQ2:!t}+C0O2SCdO6QC1!tw&C0!tq/C0!tk,d!tk&C!s=%!t_':!t_%!tZ-3QC^!tZ&!~h$!tZ1?!v_-!#3$&fLQ2?!vc0!#3B'2SCeO6QC3!vg-!sC'!vk3!#3w+!u&'e!vo-!s\,!sQ0!u>'?!u>46QC]!u>'4!u>4D!vr'5fLQ2D!vr,5O2SCfO6QC6!vr'5!vr0!-SM'QCf!vr'5!s=$!tZ'D!tZ4;QC\!tZ'7!tZ4G!vr+!}/+1SCgfLQ2G!tg,gO2O6!t?'7QCg!-[R'Cg!to0:!to+!-]%,CgQC:!-]%%C9!-]%1Cg!-]%'C:O!-]%5!sd$!uW,G!uW4?QC[!uW'<!uW4J!w3'>fLQ2J!uJ,>O2SChO6QC?!uB'>!uB0>!w3,h!tZ'>!s=$!tZ'J!tZ4BQCZ!tZ'@!tZ4L!tZ'AfLQ2L!tZ,AO2SCiO6QCB!tZ'A!tZ0A!tZ,i!tZ'A!s=$!tZ'L!tZ4EQCY!tZ'C!tZ4O!tZ'DfLQ2O!tZ,DO2SCjO6QCE!tZ'D!tZ0D!tZ,j!tZ'D!s=$!tZ'O!tZ4HQCX!tZ'F!tZ4R!tZ'GfLQ2R!tZ,GO2SCkO6QCH!tZ'G!tZ0G!tZ,k!tZ'G!s=$!tZ'R!tZ4KQCW!tZ'I!tZ4V!tZ'JfLQ2V!tZ,JO2SClO6QCK!tZ'J!tZ0J!tZ,l!tZ'J!s=$!tZ'V!tZ4NQCV!tZ'L!tZ4X!tZ'MfLQ2X!tZ,MO2SCmO6QCN!tZ'M!tZ0M!tZ,m!tZ'M!s=$!tZ'X!tZ4RQCU!tZ'O!tZ4Z!#3/,yO1SCnfLQ2Z!tb,n!#3&-OQCn!#3&+n!tj0Q!#3&7nQCQ!#3&&P!#3&2n!#3&+Q!#3&7n!s}$!uR'Z!uR0!uI&S!uI4\!v}'TfLQ2\!uA,TO2SCoO6QCU!u9'T!u90T!v},o!tQ'T!s=$!tQ'\!tQ/!#Pk<J!#H#$KQ@L!+o}$fJf1g03FCf1Q2^Q2^Q4df0O5O2i2P2Hr!tE$P!s+$0g03GNSCp!+p&,E!#Pt%!s;0D!#[n%!s;0A!#ip%!s;0>!#{{%!s;0;!$:-%!s;08!$T9%!s;05!$rD%!s;02!%<O%!s;/!%<X$@1!s;1{!&4e%!s;0x!&bp%!s;0u!'<{%!s;0r!'s-%!s;0o!+jF$!s;/!+jJ+?ng03H\!s@+O2Q@k!#R?/3dQ>d!'{}-@m!+Qx&nO2SCq!+Qx&mO2SCrO6g03IhSCsQ2hQ2gQ2iQ!3J'$CqO1Q!-`9%!'{k$e!t766U!#S=O!#P#?!'{j$!4>jM3dQ9_Q6!,0}@!sL$9!tw$eQCqQCrO6O7O9Q@nQ@rQ!uo/9fQ3]Q@pO1Q!-[a$2!'HN$!uo5k!uoqq!uoVz!uoHt!uo&!+h`&!uo$uQ@y!uo1}!uo$wO1Q!-Vy$2!&q1$!uo5q!uop!&q0$!uoQ:B!uoG:<!uo'!'w7%!uo${QA0!uo0:E!uo$}O1Q!-Ql$2!&El$!uo5w!uoqP!uoVY!uoHS!uo'!'D2%7O9!&mx%!uo0\Q3]QA4O1Q!-L:$2!%vO$!uo5}!uoqg!uoVp!uoHj!uo&!&m,&!uo$8QA<!uo1s!uo$:O1Q!-F;$2!%S2$!uo4?4!uoq~!uoU;8!uoG;2!uo'!&B$%!uo$>QAB!uo0;;!uo$@O1Q!-?o$2!%3m$!uo5:!uop!%3l$!uoRO!uoHI!uo'!%r{%!uo$DQAH!uo1R!uo$FO1Q!-8~$2!$pP$!uo5@!uoq]!uoVf!uoH`!uo'!%Ov%!uo$JQAN!uo1i!uo$LO1Q!-1h$2!$Y3$!uo5F!uoqt!uoV}!uoHw!uo'!%0q%!uo$PQAT!uo0<1!uo$RO1Q!-&,$2!$En$!uo5L!uop!$Em$!uoQ<E!uoG<?!uo'!$ml%!uo$VQAZ!uo1H!uo$XO1Q!,y}$2!$6Q$!uo5R!uoqS!uoV\!uoHV!uo'!$Vg%!uo$\QA`!uo1_!uo$^O1Q!,qP$2!$'4$!uo5X!uoqj!uoVs!uoHm!uo'!$Cb%!uo$bQAf!uo1v!uo$dO1Q!,hV$2!#{x$!uo5^!uop!#{w$!uoQ=;!uoG=5!uo'!$4]%!uo$hQAj!uo08WQ3]Q?cO1Q!,_W$2h!,_W8?b!uoqE!uoVN!uoHH!uo&!$%a&!uo$lQAn!uo0=>!uo$iO1Q!,VG$2h!,VG8?h!uoqX!uoVa!uoH[!uo'!#ym%7O9!#Vw2i2Q4HDT!0K=$Qi2R3HDT!s3$R!s9%!s2qi2S3Hms!s3$S!s+$=i2T4__rc!s4$T!u]$Si2U4Hinv!s4$U!3r5$n211100001012!s/$0!/MY$=i2V3Hf!#X_$V!sSEW2H!6a\$W!sRC!s+$2!sL'0!sL-123000i2X1!wq%Xi2Y4Hsok!s4$Yi2Z3Hf!0Bv$Zi2[3Hv!s3%[i2\5Hpin!uy%\i2]4Hsc!x%%]i2^4Hsc!wS%^i2_3A0!sA%_i2`3U27!s3$`i2a3U!y/&ai2b3U!yB&bi2c3U2!#^Q$ci2d3U2!3hK$di2e3U2!3hi$ei2f3U2!t%%fi2g3U2!tC%gi2h3U1!3ik$hi2i3U1!3j1$ii2j2U!s?%ji2k2U!s>%ki2l2U!sq%li2m2UW!s2$mi2n4UPB!s@%ni2o4UST!sZ%oi2p4UST!sB%pi2q3US!s3%qi2r3US!sN%ri2s3Hf!+VR$si2t4RODP!s4$ti2u4ROD!y[%u!s:%!s2%i2v3HI!/vn$vi2w4HOU!yn%w!x9+0!y3;x5Hstr!3y1$x!xh7!sU1y3HPB!s3$y!sSEz3HHD!s3$z!sSE{3HPV!s3${!sSE|2HW!s2$|!sRE}2HS!s2$}!sRE~3Hsp!s3$~!sS=i302RFpB2130i312Ch!s2$1i322Cp!s2$2i332Cw!s2$3i343HolpB0134i353Hao!s3$5!weD364Eout!sT$6!sTE73Ein!sS$7!ubD382Lh!sR$8!sRE92L!v5$39!sRE:2Lw!sR$:!sR?2!sR$;4HGOT!vE$;i3<3HR!s3%<i3=2HC!sm$=i3>3_H3!s3$>i3?2MF!s2$?!tZE@3_H2!sS$@!sSEA3_H1!sS$A!sSEB3HR!tn%B!sSC!w~EC3_H!s3$3C!sSED2_H!sR$D!sREE2Zs!sR$E!sRC!sL$1!uAC!sL$2!sLH3!xlC!w0%i3F2MP!s2$F!w<EG2M!~&$3G!tRHC!sxEH3Hpb!sS$H!syHD!syEI3Har!sS$I!sSEJ3Hsc!sS$J!sS'1!|=<K4Elb!x?%Ki3L3Eh!s3%L!xxEM3Ew!sS%M!sS=i3N3HS!|x%Ni3O3HRZ!s3$O!t/EP2HB!sR$P!u>+0!u>;Q3HDI!~G$Qi3R2P!}+%Ri3S2P!}e%Si3T3P1!s?%Ti3U3P1!|0%Ui3V4reg!uC%Vo").
Qed.

Lemma repi_blk : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> FRM m regs0 -> getr regs0 1 = ra -> getr regs 2 = zw SP ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs regs0 m1 m X HDI (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) P1 P2. open_di HDI.
  pose proof (dsh_ret _ _ _ _ _ _ _ _ _ _ _ HH) as Hret. rewrite P1 in C1.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  run_gen_open ([(2, EVar 33%nat)]) 20%nat NoDirs
    [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44);
     RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)]
    NoPins [(35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64);
            (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)]
    [bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19);
     bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
     bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|].
  split; [| fr_weak Hfr].
  intros r Hr. apply FillWin6D_free.reg_in_true_In in Hr. cbn [In] in Hr.
  destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]; first [rewrite P1; reg1 HR Hfr | reg1 HR Hfr].
Qed.

End Walk.
End FXG.
