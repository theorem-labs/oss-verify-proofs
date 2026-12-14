                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): its slow runs over a text-local symex_open (E1/SymEx2Tac.symex word for word, its `run` written E1.SymEx2.run, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_3 () := KReplay.lz_vm "#%+wI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C9!t-T2E16MemRel7frangesC!tsU4D17b3D6U9DeflKit6u2DI!sod6uApi8DEFL_K6u!sui9!su$FR6u!vK`9!s7$_outI!yt=Z!wXb:in_!w[&!yr25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!s_>t!|B>Z02C!t\8not!tu82eq!};/!|':2!vIY7BitsLib2BR!y7_6Segs6u8s6u_segs!~OG1!|8jFd!wm=mulC!#3;q>ds_lit_bufsize!u;jRZ!tvs9ds_window!t$s7ds_prev!s~whead!s~wstrm!w$x_!xsZ!t$@<ds_hash!t'%!~7`6BR_out!skY8DSLayout;dsl_scalars!sqb:dsl_arrays!vUf9TreeM!s0$tree_len!toc9dsl_pendA!#9t_6mapped!t[b8dsl_SIZE!snb=p!uI$ing_buf!uO`5cells!#:/;3nat!#Cx-!sE71!xhf6ZIface7arr_get!#85v!vP/!u#qlen!y/cp!#8+&!sna6p!#7r$!sldhea!{S[Z!#3l&z!#3lk6p!#8A$!t_a9zsl_input!#=}^!yn$BlkApi6u:zsl_outA!#H`eKit6u6RZmisc!ssi3CST!ual5rod!u\k3GDo!}:m3arr!#37r8cs!yA&!#Ed;ad!#F%<6of_natC!#I^;length!u+s:cs_out_!#CUu<cs_avai!{U$!#M#?!#J$i<region_facts!wL=p!#62[!~u'6zp!#B2]!sl'5zp_i!#8UV3D6S@DeflSlow6_1_free6wf_lbsC!#Zn?;bv_unsigne!zH44Znat5Nat2Z9is_nonneg!vd<>pow_po!sN'!#Qo74True!#Sg=:pow!sf&K!#RW:1!#[\;:comparison!t2>7!sL%e!#?v;4list01I4!sg&9micromega:ZM!s1';!s|%!we$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!vaA!smJ5!t_E3!x:<8B!v<&!sH6!{g-CZ!sT$Checker_sou!xo?bool!#]I=!sF%1!t@A=!t@0!sR6!{_&4find!#96h8apart_ij!t<6;ZifyClasses;rew_iff_rev!#`Y2Peano2lt!siB5mkrelI!#M;?0!#7H=6inj_l!#9xY:FillWinMem5!ui$!u;,5Lists7ListDef3nth!xT=prod!#exW!#:^'!#DW%_free:zr_!#=V$!#Pi<!tA%1!#8{73and01!#JTaA!#X5,!sE%!#9-A!~k7!#9-:2!~,D5Psatz06!sOK!tLO!#6nF6!sJF3!#hr8or!#;^3!s@%5Fals!#pjb<disj!#l:&!#5ED7!#L1cSlow6u_8B!#]?$!sJ%_out6u!vBF7!#lO76eq_ind!v#`?cell!t]-!v&E5!t>a!t8+_tra!#_AZ!ss&@!ss,weaken!#7]h5in_F!#8QjRZ!sC%!#TJiin_GDoC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tG_8Defl6u_15HREGSC8!sqT8PropExec4getrK!#~[C!#728!#Io$1!#KR@4BvW!#bgY:SymEx2Expr2zw!u]V5Hoare6ret_ok!#SYs!#ap+!#UD<modulo!#Q[<div!#x[9x00I!uhU6CatSim6msteps00!y2`mks!#^O_!#x|%7s6u_romC<!{Ye33FXG4Walk6psm_s!#AQY9!yp%Tac6reg_in!#FCA2!#3-h9dsh_flush!#4ui!#n:$_i!#E]59SatDivModCZ_mod!#T0%!#UG&!sWBdiv!sW3!#FB:f!wKX!#DK73ZRF!t7=s!#Iwe6uApi5dpu_S!sri8dpu!#ylZ!su66dpu_in!ssnza!#j;cp_zalloc!tdof!tdb8zp_zf!#=Xa!#<7'9frame_img!#E%c!#j4&6zrh_S8!svl9zrh!z#$!sym7zrh_PB1!swl5zrh_O!su_4DS6u<ds6u!#<J'!#Ea^4cell!t^d@!t^/_bufK!#SO96Forall02I!u'Y!#:4$8sidecond!#Md[!sn'c_deno!#;jc3mkE!#7=<app!#<scNoVals!smc2F0!uadF0'K!x'i1K!#J,?5Instr;branch_!sX$2K!#GMb4expr0;!snj!t^k1!vpj5!vpT5!u8j3!tHT1!tHj8!snj=!wJj3!sn`6!#a1$!y$l6!#Pgde!#ZH`<cell_read_!#}l3!#O1$8!#[V$_r!#lUH1!#P;;9mod_small!#hDA9and_morph!sOB6eq_iff!u,9!#ip$f!t;C6mkapp2!sLB3in!#k568ZifyInst7Inj_Z_Z!#jnDapp!#R3^3rdn!$M;C1!#Zh:?!s<26BvBase=bytes_le_to_Z!x/<4lxor!#Ub<ltb!wP85proj2!#Vb<ltb_ge!sFAl!$-,<7add_0_!tg=4land!$'_?3!#<eb9symex_ret!#B9B1!#AI_9scs!#AJh=!t^%_o!#r}$!stb7pins_okI!#8;h0!#mpJ5!sOK7!#6gdv!vDd8vb_go!#DWe8f!soj7rg!so$I!#;[f!#Id`7flat_ok!sk`6sok_ok!#5UJ>Riscv!sE+8store!tR\!vu,>!~m%!su'!#dP2!#|k%e!#|%Ee!#9GA7!#}z%!#6<<to_na!#35c8!y?&!z0d;!v9&ou!#^L`!#XI'4dfCu!#Bm_9sym!$j9%1!{oasentry00K!slg!#HPj:I!v;j!~>a3run!ySd!v8$!t]%!$jo=N00!#r2@5bv_eq!#4]`regs!#4]d_reg!#7ldchang!#J#Z!sn-sr_pi!#|+[!sn%5sr_id!v5ainv!vyc4s_pc!sh`9mem!#BJ^!v-+_log!#IiU7CatExec6wbytes!#IIRZ_to_le_!sc%!#3Qczw_!$RAi=DI_st!#dM'!szU!#zt?;se!t&_!#tS6!t~&b!tys?!ty-!$_bus!$acg!sx&5wrap8!$L,9x!$R8j7DI_eq!#}K`!#oz+HREGS_via!#5nb:!#|R$_sub".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.


(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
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
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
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
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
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
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* this text's run_gen over symex_open (its own pins / dVB / pv / F0 arguments); goals 1-5 = the five asserts, goal 6 =
   the run goal *)
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

(* [comment removed for export] *)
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

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma DI_scratch : forall m1 m m' X (Fc : franges),
  DI m1 m X -> agree_out Fc m m' -> (forall x, in_franges Fc x -> sp - DEFL_K6u <= x < SP) ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_3 ()) [] "#+7bp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]g004=g005BS1=p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006KS1>g007ZS1?f4f3f1O<g008jS1@f1f4f3O3g00:1S1Ag00:OS1Bf3f0O2g00;WS1Cg00<2S1Dg00<NS1E!t%$Q1>O2S1Ff1!sO$<kS1Gf1Q!sD&g00=GS1HQ!ub%IO2S1JO2O2S1K!uO%i201xpB1120Q!u}$=eS1Lg00>>S1MQ1;f7f0O1g00>XS1NQ!v4%OO3O1Q1LQ!sI'1O1Q!s<%!s}%!sx%f3Q!v>HQ1>Q1?f8f7f5O<Q!ua$?:S1Pg00@;S1QQ1H!xF2AGS1RQ!x`4Q!s;,R!s+'!xm&SO1S1TO1S1UO1!s$,S1VO1S1W!s:/O1S1X!tB2!sq$RQ!sO5Y!sO7!s+%V!sR1O1S1Zg00Al!u~=O6S1[!vK1g00C5S1\g00CRS1]!sV$O1!tE$!{:$^O2S1_f8f6O;!v[%E1S1`!w?M9f8g00F:S1af6!x[$GTS1b!s2&HlS1c!s2&JDS1df6O1O?Q1C!xm$Ag00K\S1ef6O1Q1e!tm&O3!sG/M6S1f!sG%f!sG-MQ1AQ1]!s?%!uO'O3O2O2O2!yRP:f8f7O<f0Q1PQ1QQ1XQ1YQ1ZQ!vl3Q1_f:f8!vH$Q!vCO<f;Q1af9O1Q1b!s,%c!s,%df9!v/0Q1e!s?%!v&6Q1f!sB%!u}79!u}9!tvQ=f<Q1af:!tv%!s,$c!s,%df:!tv4:!tv>:!tv;:!tv5!wsP>f<f;!ws%!uON?f>Q1af<!uO%!s,$c!s,%df<!uO4=!uO>=!uO;=!uO7!s{->!s{>>!s{;>!s{3!vJPBf@f?!vJ%!tT'@!tT>A!tT;A!tT5!s]-B!s];B!s]1!u1PFfDfC!u1/ffD!t6;E!t61g00NS!}~DHfFf=!#9#&OXS1g!sY/fH!sR'fFO8!sK%PcS1hQ1Q!sB%fFO4!s>%QmS1ifFO1!s5%SDS1j!sM'p!sM&Q1@!tT+fH!w>$g00TMS1k!su%g00UQS1l!wY&kfHg00VYS1mp,1pO1Q1_O3Q19!#<#'!sr&0O!#<'&S1n!#<D+J!#<D9!~u%!s$'!t9$!un1I!un+G!un$Q!ui%!s=$fG!uB&ifG!ud$Q!u_%I!sV&!u_4I!uD+!sf$Q!uU-IQ!uP5!u6-K!u6F!yfPKfIfH!yf%!ug1K!ug+I!ug/L!ug$J!ug+J!ug/L!sV$J!ug5L!uV+L!ug3L!ugAN!ugH!tl'M!tl$K!tl+K!tl/M!tl$K!tl5M!t[+M!tl3M!tlAO!tlD!wSPOfMfL!wS%!uE$O!uE$M!uE+N!uE/P!uE$N!uE5P!u4+P!uE3P!uEAR!uEF!tW$O!tW/Q!tW$O!tW5Q!tF+Q!tW3Q!tWAS!tWB!vtPSfQfP!vt%ifQ!u0/T!u0$R!u05T!tw+T!u03T!u0AV!u0D!tK'U!tK$S!tK5U!t:+U!tK3U!tKAW!tK@!vSPWfUfT!vS%!t|$W!t|$U!t|5X!tk+X!t|3X!t|AZ!t|B!t61Y!s}+Y!t63Y!t6A[!t6>!v2P[fYfX!v2%!tg-[!tV+\!tg3\!tgA^!tg@!sh$]!sy3]!syA_!sy<!u`P_f]f\!u`%kf_!tR3`!tRAb!tR>!sf$a!sfAc!sf:!u8Pcfaf`!u8'c!t?Af!#Sq:Z!#LgFefc!#Lg%!#</0f!sK'fd!#</-!s=$fd!#7z'dO!#AV%WfS1o!sH$!t|-HQ13O1g00XiS1pg00YHS1q!u>$g00YgS1r!#Os$[9S1sfdO1O2O7!t%$M!s?%\XS1tQ1AQ!sE'!uy&!|l1f!xK+f!x\3f!v[Ah!#B0I!x&Nhfffe!#?z6h!vq+f!vq/i!vq$g!vq+g!vq$Q!vl%i!vl4Q1pQ!vb&Q!v]$Q1sfg!vX2Q!vS+g!vS<i!vB+i!vS3i!vSAk!#E]L!uX$j!uX$h!uX+h!uX/j!uXIh!uX<h!uX<j!uG+j!uX3j!uXAl!#F#rlfjfi!#AR,l!v1$j!v1+k!v1/m!v1Ik!v1<k!v1<m!ux+m!v13m!v1Ao!#FIJifl!uC/n!uCIl!uC<l!uC<n!u2+n!uC3n!uCAp!#Fxppfnfm!#C&&n!ut/q!utIo!ut<o!ut<q!uc+q!ut3q!utAs!#GOH!u7$r!u7Ip!u7<p!u7<r!t~+r!u73r!u7At!#H/ntfrfq!x'%!uh$t!uhIr!uh<s!uh<u!uW+u!uh3u!uhAw!#HgF!tU1t!tU<v!tD+v!tU3v!tUAx!#Hqlxfvfu!#[Q-!u-'v!u-<y!tu+y!u-3y!u-A{!u-@fk!#bTO{fzQ1afxO1Q1b!s,%c!s,%dfx!#bT'!yb${g00]jS1u!yg;!uk%afy!uk%r!s5/!ys&!so+_2S1v!so-2!#o/'w!sw$!sz%O1S1x!t#'b!t#1b!t#9`8S1y!t#'wQ!se,c!se1c!se-g00a>S1z!sj'bIS1{!sj%!vT&1SQ1d!sX$6!sV%cOS1|!sV$!sH$!sD'4!sD%dXS1}!sA23!sA%elS1~!wfM|f{!sg'<g00g9S20!sK$!vx&!u~&!uF&!sQ'5O!#:g/!{0N}f{fz!#3G,}Q!x^E{!x^1{!w]3~Q!xY,!wX/bf|!x?1|!s`6!x::!s`0c!s`0z!s`&!x07|!x0&Q!x'%~!wh+|!x'&Q1}!s<2!}L%!wyMp+01@f~!se'<Q!ww-|!ww%!s,$!u'$!sL'!ww2!uv&!sq$!v[<}!v[1}!v[2!sc&!v^:!sc0c!sc0z!sc,!va7}!va0!sO$!vN+}!vd,!s?5!vgWA!tW&!sh%!vj0}!vj%!s,$!u7$!sL'5!{aYp+01B!x'&!{g,!s<$!wI;!sT$!wL0!s8+!wO2C!wO;!u[$!wR0!s8+!wU2C!wU8!sT'!wX1C!w?'!sE'!w[-!sB4!w^WD!t`&!sk+!wa/!s:&!v,&!s0$!uL'!sX-5!{W:D!vI?B!vI4B!vI6D!vI<B!vI4D!v,/B!vI1!sB4!vIWE!t`&!sk+!vI3B!vI+B!vI+B!vI+B!vI/!{6SFp!wr+!{91F!w'?D!w'4D!w'6G!w'<E!w'4G!vg/E!w'1!sB4!w'WH!t`&!sk+!w'3E!w'+E!w'+E!w'+E!w'1!u\-H!u\<F!u\4H!u@/F!u\1!sB4!u\WI!t`&!sk+!u\3F!u\+F!u\+F!u\+F!u\,!y_SJp!w'+!y_%!v>'J!v><H!v>4K!uz/I!v>1!sB4!v>WL!sp$!sk-!v>3I!v>+I!v>+I!v>+I!v>/!u--L!tj/J!u-1!sB4!u-WM!sp$!sk-!u-3J!u-+J!u-+J!u-+J!u-'!xDSNp!vS+!xD%!uh'N!uL/L!uh1O!sB/M!uhZP!sp$!sk-!uh3M!uh+M!uh+M!uh+M!uh,!te'P!te/N!teZ!us$P!sk-!te3N!te+N!te+N!te+N!te%!wMSRp!v0+!wM%!uG$R!uG/P!uGZTp+0!}H+Q!uG6Q!uG+Q!uG+Q!uG+Q!uG'!tGTU!tL$!sm&R!tG6R!tG+R!tG+R!tG+RO1O5!vfSV!uh,!vf%!u%QW!sj$!tO&T!u%$1Cg00hCS21!sG$O1Q1C!sz&!s6+Q1@g00iRS22!t1@!t#&UO1O8p+01X!si%!#UK%!s3$Q1FQ1>!#UH3p+01Y!#WS@!vz1V!vz+V!vz+V!vz+V!vzWZ!u%-<!tO%f0Q!v6%Y!v62Z!v6'Q!v1IX!v1'[!sd%!v1-Z!v1>\!#Z^A!t`-[!t`RY!t`'\!sd%!t`-[!t`>]!t`>!wi2Z!wi+Z!wi+Z!wi+Z!wiW^!u#-!wi+!uz,]!uzR\!uz'_!t'$!uz/^!uz>`!uz?!tNO]!tN'`!tS$!tN/_!tN>a!tN<!wH2^!wH+^!wH+^!wH+^!wHWb!t}-!|3,!uhL_!uh'!sn$a!uh/b!uh>d!uh=!sf+c!sf>e!sf:!vN2b!vN+b!vN+b!vN+b!vNWf!u5$!tn$!vN/!u$$e!u$>h!u$Ie!u$+e!u$+e!u$+eO1O5f!sZ3f!sZ+f!sZ+f!sZ+f!u\%!#hm1!s_$!#z:%\Q1w!$ET,2S23!x6&!sX/b!sX-!$F$7!#NL,!sM&f!sM2g00j\S24g00kjS25!tp&gO1O1Q!s5%!sW&1S26!t'-g00mCS27g00m`S28g00n@S29!sA%n`S2:!sr/O2O1S2;g010;S2<!sA/S2=O2Q27Q28Q!sf$Q!sa%!tF'O2S2>O1S2?Q!s_%!t_,@O2S2A!td&Dg011XS2BQ!sw$1DQ2?Q2;!#NN&!#FXV!yY$ip+01h!#k]4!wv$i!vu$!wd=j!wdIj!wd9Q24Q!wZ+j!wZ%!wK/!vT6!sO'!w7%CQ!w2+!s<$S2DO2Q!vQ,Q2BQ!s9$!vL&C!vL1!uH7k!uHIk!uHFk!uHKk!uH,E!uH,!s<$S2F!uH5F!uH,E!xl]op+01mp+01l!xl5!v&$m!v&In!v&Fn!v&Kn!v&,G!v&,!s<$S2H!v&5H!v&,G!xJ>!tw$o!twFo!twKo!tw,I!tw,!s<$S2J!tw5J!tw,I!wyZ23p+021p+020!wy5c!sC$!uYE22!uYJ!sO%!uY%K!uY+!s<%S2L!uY5L!uY,K!wP2!tN/3!tNK3!tN,M!tN,!#uX$2N!tN5N!tN,M!w#Y7p+025p+024!w#'!u0/5!u0K6!u0,O!u0,!$mI$2P!u05P!u0,O!{$3!t/87!t/,Q!t/,!s<$S2R!t/5R!t/,Q!v7W;p+029p+028!z8-!ti89!ti'!tf,!s9&!tc3!sE':!sE&!to&!sx4!sF&!s&$2!sf6;!sfB;!sf,!unS!s'$=p+02<!un%!tH1=!tHB>!tH,g0126!tJC5flushp,2ra!tW/,2HHO<!up$!us$1>!sD$!tG$!s0$g013IS2SQ1wQ1H!$m}&!s%+!|A&TO1S2U!s2%VO1S2WO2S2XO2O2S2Y!t,,2Bp,1SO2S2Z!s5$7p,1S!$n`<2!t8-!$$0'2[O1S2\O1S2]!u{$!s$0S2^O2S2_Q2XO2S2`O2S2a!tO'GQ2B!#|?'!v{&7!#|P+23O2S2bQ!u/'c!u//!#t3'!s^,v!s^0d!s^+e!s^1y!s^3!#li'!#F+$!#6Q'2S2fO2S2g!sp+h!sp1m!sp'S2i!ss'!s:&Q1_O2S2j!un&kO2S2l!sd1{!tV3!s7&!wF3!x<%m!vp,nO2S2o!tc+p!s}/g013fS2q!z&$!t'-!s8+Q2AO2S2r!se+s!sb/4lS2t!sb-G!sb$!s8'!#9w%26O2S2uO2S2v!sm+wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!~2%2YQ2~!}USDp+02Bp+02A!}U$!sk&CQ2aQ2}!stSHp+02Fp+02E!st%!sk%CQ2cQ2|!stSLp+02Jp+02I!st%!sk%CQ2eQ2{!stSPp+02Np+02M!st%!sk%CQ2hQ2z!stSTp+02Rp+02Q!st%!sk%CQ2lQ2y!stSXp+02Vp+02U!st%!sk%CQ2pQ2x!stS\p+02Zp+02Y!st%!sk%CQ2sQ2w!stS`p+02^p+02]!st%sQ2wg0161!sT&3HWF!#9L'!$14'!$m\'!{T$!${v+!#6a+6O1S30O2S3!#:5%9Q1!zH$ag017@S32Q18f!sG$3O2S34fof1p+02_Q!sA%1O2S35f0!tK,FQ35!t?%35Q!%&B$g017jS36!#9O2d!#9O$S37O1S38!#3C%28Q37!s>%9Q36Q2>O1S3:!sD'?O2S3;g018OS3<Q1wQ2WO2S3=!#6r&wO2S3>!sU'W!~I&B!~+$!#VA$S3?!s/'@!#4`&!s\$Ag0197S3Bg019SS3C!t,%f1O3pB0000i212HapB0121S3DQ3AQ3B!t9'!t-+pB1!sF$EQ!to%!w$%FQ!td+30!td+31!td,G!s/'H!t#&!tO%30!tO,!tI'I!tI0!sk,!tI'Jf1g01:7S3Kg01:Qg01;7!u_'O2Q3>eS3LO1S3MQ3Gf4Q!s3%NQ3?Q1AQ1Ag01;XS3Og01<8S3PO1g01<dS3QQ!s3&=DS3R!sP%=bS3SQ1Af2O2S3T!tJ$>@S3UQ!$,i$S3Vg01>^S3W!s8$g01?<S3Xg01?`S3Y!s;'@KS3Zg01@jS3[Q3[g01AJS3\g01AjS3]Q!sQ&Q3ZQ!sG$Q!sB$BNS3^!sB:C2S3_!tt%C]S3`!s1%D@S3a!u_$!{=$bg01DcS3c!s9$!#>a46!#>5/3dO2S3eO3S3fg01EFS3gQ!su&!#>y%2S3hO4g01EmS3iO7S3jQ!tq9Q!tl$Q3hg01FMS3kQ!tr$Q3bQ!t]&IO2S3lO3O4Q3iO7O7S3mQ1NQ3[O1Q!v29Q!t=EQ3kg01G4S3n!s7$fQ3e!t2-O8g01GW!si,\O2S3og01H9f0f2Q!yn$HkS3pg01IKS3qO2Q1MQ!s6%kf0f!y}$qO3dg01JW!~W$Bf1O3O4S3ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{e$5i264__x2!s4$6!zn%!#4,&Ef0Q!wg%sf!#5O$f1!s<%!vg%tO!zb$u!sV,1!sV&v!z|%wQ1Gf2Q27Q3v!s@$O2!|k05!s+$6f0!#5X%;O2p,2spf9O3i277__arith!u-$7i286__sat5!s6$8i29!s6%3!s6$9i2:!s6%2!s6$:!s<';!s<%4!s6$;!sb'<5cstr0!s5$<i2=4cstr!s4$=!uE+!#90$!uH%x!tq&!uN$y!#7;%y!uQ$x!uQ+ei2>1H!sl$>O2i2?2Hx!vw$?!s+$0Q19Q34!#ek-2!#gm:g01K6S3z!#J?]Q1q!$Dd&g01LES3{g01M0S3|!sA-!#6<'!#;1%O2S3}g01MHS3~g01MmS40!{=$|Q28Q1Gg01NLS41Q1qQ2BQ3K!zM%O2S42!$E|+!#;~%!sD%!t%,43O<Q!#:\4b!#:\%44O1S45!#:\+44!s>%6Q3:Q3;Q3=Q3@Q3DQ3EQ3FQ3HQ3IQ3JQ3MQ3GQ!#6r$3OQ3PO1Q!#6]%Q!#69%Q!#6/%!~+Bc!uE,7Q3kQ!#4w+!u8&8!~7&Q3oQ3!yI%!z0%!zF%4Q3}f!yn%7!z'%!zG%!zS/!zI/!z@%!z8%O4Q3{Q3|!ve,p!s%7xO1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?!#@6%!#@M&!#Oi$!v|$@O1S4AO2S4BQ3~Q!xK1Q41!x2443Q4?Q4A!x;&!sb%CO<Q45Q!w_~!w_248!wT,!tQ%D!wOC4B!wO]O@g01NnS4Eg01P5S4Fg01PQ!#5w$O2S4GQ1qg01Q1Q1>!}O%2sp!}T1O6S4Hg01RD!#6V%2BQ2BO4S4IO4S4JQ4FQ4G!w6+4HQ4IO4O2Q!~Uex!y_'qQ1xO2Q3>!xZ:!}z$42Q1xQ1w!}e'wO2S4K!}`8c!}`'LO1S4M!}`-L!s>%N!y#~!y#1!}U/!u$$O!}PD>!}PexQ!|k+w!zG&P!vz:!vq$4K!|L&!|A%MQ!v@~!v@3OQ3kQ!|6FP!|6_Q4EQ!{2,x!{,o49!{,,49!#:H/!#]['4QO2S4R!{EB49Q4Q!#4o&!sX$SO<Q38Q39!zn~!zn<!tQ%T!w_DR!znd49!zn+4Q!zn&U!vK9!vB%4S!zn/!v@~!v@6T!znJU!znl49!znp:!zn-:!zn,^O2S4V!zaC:Q1^!#7$&!sX$W!#7$7e!#7$&XO1S4Y!#7$,X!s>%Z!#7$~!#7$;!u$$[!x%DV!{8e:!#7$+^!{8&\!{8:!vq$4W!#7$/YQ!v@~!v@3[!{8J\!{8m:!{8p;!{8-;!#7$-2[O1S4]O2S4^!{@C;Q4]!#6{&!sX$_!{@8f!{@'`O1S4a!{@-`!s>%b!#7R~!#7R;!u$$c!x1D^!{@e;!#7R+]!{@&d!{@:!vq$4_!{@0aQ!v@~!v@3c!{@Jd!{@m;!{@p<!{@-<!#?B/SO1S4eO2S4f!{@C<Q4e!{@'!sX$g!{@8!$7z%S4hO1S4i!{@-h!s>%j!{@~!{@=!u$$k!x1Df!{@e<!{@,e!{@&l!{@:!vq$4g!{@0iQ!v@~!v@3k!{@Jl!{@m<!{@p=!{@-=!#7Z/TO1S4mO2S4n!{@C=Q4m!{@'!sX$o!{@8h!{@'pO1S4q!{@-!#{8$4r!{@~!{@=!u$$s!x1Dn!{@e=!{@,m!{@&t!{@:!vq$4o!{@0qQ!v@~!v@3s!{@Jt!{@m=!{@p>!{@->!#7Z/5O1S4uO2S4v!{@C>Q4u!{@'!sX$w!{@8i!{@'xO1S4y!{@-x!s>%z!{@~!{@=!u$${!x1Dv!{@e>!{@,u!{@&|!{@:!vq$4w!{@0yQ!v@~!v@3{!{@J|!{@m>!{@,g01RdS4}!%RLEp+02kp+02jO;S4~Q1!%vFOp+02m!si$!$Mf$2j!$S?&!s0%c!s0+d!s0&O?S50!t4$!$Ca$e!sH+!$HT+S51!sH-f!sH+!$C{+S52!sE']!sE+!%p#+S53O2S54O2S55O2Q4}!%Q/1!ul%!uP'!sg$!%Q5+!sC,!s?$4S5!$to$i!t8+!%$6+2k!%AQG!us'2S57O7S58!uV-t!sI49Q1_O3S5:!sL$!%>++!t>$O3S5!%WD$k!tw+Q1lO3S5<!s=-!%>;0S5=!$Y742m!#rJ9S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5D!yx$S?!vp3!v?$l!vz5p!$2=&gQ!#ws&p,1S!$,0$Gf0!$<o'lO2S5E!$-+$B!sn$f!v/$F!t+$f2f0O2S5G!$,e'f2O2S5H!#w|$!&1&%5I!#6:5!$N3%S5JO1S5K!#6:+5J!s>%L!~xAp-0!u1$!$%t%TPS5MQ3Pg01U0S5Ng01U\S5O!sD%VES5P!~d$9O2S5QQ!s?$Q!s:%1xO2S5R!s4'qO2S5SO3S5TO3g01VnS5UO2Q!t,$Q5N!sb04:O2S5V!sv1!#v4&S5WQ5SO3O3Q!sh$!#4n%O3O3S5X!#4u+RQ1A!s+7Tf3!#5:&O4S5Y!s5/!s23!sd5!sD%f3Q!$+Z$!}5$ZO4S5[!sb9!sV2!u6$\O4S5]O4O4!#6c+X!#6c8!$%P9!#vG?!$&Y$aQ1AQ2UO2S5^Q3eO3S5_Q!$'j+!$Ch$SO1S5!#U:$5a!#7j'!t+?5aQ!$'e'5^Q!$'Z05b!$'Z+!uGn!u$%6O2S5cQ3gQ!tyQn!s2$c!#yW&^O2S5dO3S5e!u/+!u+Bg01WZS5f!u1V!tK%_!wG&g!u4$c!u4Ie!sS$_!ts4g01X>S5h!sb7f5O6S5iO8O8O8!#<{:!$,V$!$,N$i2@4__x3!s4$@i2A4__p!$,x$A!~j/!#48%3sf2!#4z$2Q!$,\%5j!sB%f2!{s%kQ1Gf3Q27f2!w3$!$;B%XbS5lQ1!$G/$Ef2!$'d$5m!s-$!s`%n!sE%f3!s^$Q5mO2O2f6!#7W'!s+/!$-A'!s+$@!s+$Af0g01Y<S5of:!#xh'f7f9fBO!#?^$7i2B7__sat0!#?W$Bi2C!s7%1!#@-$Ci2D!s7&1!s7$Di2E!s7&!vd%E!#@+-Q5oe!s0$>i2F3Hin!vY$FQ1LQ5FO1S5pe!$,^-g01YYS5q!#9;$!#:o&e!#7o5!$dJ%S5rO1S5s!#7o,r!s>%t!#CiL!x7&!#Co25\!#4,v47Q3gQ3b!zv&S5uQ!zj:3O6S5v!}4-5u!zsHAS5w!zZ'!$LH%f0O2f!$L{&Bf1!$4[5AS5xf0Q2`p,1Sf\O!s~%!#EeSS5yQ5sQ!wE9<Q1w!$6a$5z!$@w+1I!#MG'!$EK%!sH${!$A&'5|!s/'}!$A&/1I!$A&35~!$A&/!sk,!$A&%60!xs95|f7!$@m$61!y$v5v!#5^F3bQ5dO3S62Q3gg01ZcS63!yJ$OQ11Q2VO1O3S64!#7>5!t'?!su$Q!sp,8O3S65!sk'!yhH!ye+f1!#43%0!#43$!$R\$!s:&1!#94$66!w>3!yx&f0Q2Z!yu$_!yu'i2G!$:d$!z#%G!z,Gi2H!sZ%6!s6$H!s`-!zC'67Q1DQ5E!tW$eO?Q4}Q56Q5Dg01[F!#Ey6!#Eu&L!#Eu+B!s;$f0O2S68p+02hf1!s4%9Q1K!#4B5!$WI$2S6:O1S6;!#4B+!s7%<O2S6=!#4EA!#9G'!#D#2!#Dl'RQ5W!#Cd+!sM3VQ5T!#D$5!#C}2Tf!#D065Z!#Cs>!s2'!#Bu~!#Bu$1R!&Um$2S6>!#>Y$6?Q3gQ3h!#>YG3h!#Bb+6>!#Bb0!#B_B!#@T\6?!ty$!#8+/!}OH?!#@Q6\b!vxm!#3c&!$L%2RQ!&TK+S6@O2!u4&!w+P!t'5!&Uj-!s%/2Q2\O1S6AO1!s$3S6BO2!$Jx-6!#C#J!#Bw$Q!#Bf15m!$IN/2!#9I$6CO2O2Q!#BF-3!#BF$6D!s-&E!#;l&66Q6DO!$kL,7f2Q6@!#Bj$!#CI,!u/$!s|$o!#BgFf0!$I~%p,1Sf7fAO!$Ik$!#5U$B!s+$C!s+$D!s+$!#B'01L!t\+p,1S!t^%!#EG'!s;'!t`&O1!#BX%!#B?-Q5yQ67O:Q56eQ4}!#Wr,5Cp+02HQ4}Q58Q5Bg01]FQ1AQ59!vv$!#X6&!%|o<f0!#X5/k!}w%FO7i2I1z!tN$Ip+02D!#\\$1cO6!s},l!#Y5?57O7g01]b!sT&jp!#\^&!s^A6Fp+02h!y/,!sS'!#Vq-!sh-\!sk,_O2S6!$|W%!#8Z%lf!uH$H!#8f$2!sj$!#Vd7!${x%S6IO1!#8T,IO1O2!#V^L!wC$!#T_?!#SC%4!#7e+4!#Ti,6JO4f4Q5\!s,$!se@SQ1Af4O2S6K!sS%!sk,L!sb,!sV,TO4S6MO4S6N!#8\D!#RT~!$m8%[O1S6O!w:%P!#RaY6Pg01^oS6QQ1AQ48Q!s/%!t6&SO2Q4[O3S6RO3!#9F~1AQ!#Rf$6P!#7,H!u3&Q6R!#7e$!#Rq5!#K$:6O6S6S!#RlL!#6k$i2J4__x!s@%J!#DO0!#Rm1v!#6++1Ef1!#7,%TO2O2S6U!#Rw%3!z8%VQ1Gf4!#R?$!}?/\f1!$7'$6W!#5/%!#7i&6E!s`%X!#7G%4Q1\f2!sS&YO2!#7h%f7!#S%KJ!#F#'5of:!~w+!#i_%!#g~&f7f9f?O8!#7`M!#Re'!vM$FQ1LQ6HO1!#R[/Q!#RV$!&6=,6G!#R[8!%5]%S6ZO1S6[!#3i,Z!s>%\!#oF~!#oF/8Q3gQ!$V9D!$n0-!$Vp&!#oXZ!ue$8!#cw'!sx-eQ6[Q!usP5wQ!#RU$!#jF+fM!#RZZ!tL<5zQ5}Q5~Q!#Q5<Q!#Q--1!#Q143V!#Q1Z!~Y94O6S6]!#DgI!#5`%h!#5X%^!#3o$!#Q?S!sv248Q6^!#Kc$gQ!#QGP6!#3|3Cf!#Q<&0Q6W!#QP4!#3X,6Y!#3J$!#QZ66!#Q`+i!$uc,!y2+PO4!y2-G!y8L!#Q[5f0O?i2K5Hpend!s9$KQ58eQ4}Q5:Q5Ap+01c!s4$;Q5@g01_R!#r_/!#Qs%+02@g01`_p+02iQ1[!sB1gQ1AQ68g01a!#wh=f1Q!#R3$6;Q!#QYC!#^x4!znY!$n_+!#;k:!$nv]!#NB+O7Q6]!yn[3uQ5lQ1CQ!$la%f1O2!#Iz$!yQ>!sX%!#u2%!$E2$f;Q2_!#;=$_!sF+!%1`'!sK-b!sK%`!sK-v!sK4d!sK%a!sK-y!sK4g!sK%b!sK-m!sK4j!sK%c!sK-{!sK4o!sK%d!#KC&!%/q&f;O2S6e!sL&r!#=4&!s$'f;!$oZ&!|B/!#6NN!tc%!#w~%!ss$O!#><&!v~+!#Lm+!v~&f!v~6!sK,!v~&g!v~6!sK,!v~&h!v~6!sK,!v~&i!v~6!sK,!v~&j!v~6!sK,!v~&k!v~4!s=$l!sL&!v~4O2!#?:%O8!#?,-O6O6Q4}Q5<Q5?Q19!vJ,Q3!#Bl$Q33Q!#|L$p+02g!%'3$>!#]s$O2!#?y0<!#4?$=Q5>!sr+!#@/+!sw-!ua%!sw-:!sw9=e!$#g$!sP-9!sP7O4!s$1Q4~!tY%0Q55g01c9!$6r]p!#PM'p!$-2Np!#ao&]!#6Y0dHp!$/C>!sg&lO1!#6f~!#6f]m!#5xmQ!#IU$!#5yD!#5_$!#5@$!#4y$!#4Z$!#4;$!#3t$!#3c'!%<o/!%Dk23!%Jc'!|15!#43q!$|''1?!t-%!tz$f!s+$g!s+$h!s+$!~t$!~U%!~6%!}}+!u@/6<!u#5!~4,:!{u/f8Q!#Mm'!#5,'!#Wk+b!tZ%FQ5GQ5IQ5KQ!$-HNQ!#Vh65\!#V475Zf4Q!#U}2f4Q6M!#g@F!#Ubx6>!#UJZ>!#Eb&OQ3hO3S6mO3S6n!#U5~!#U5&>!#gJHn!#U&:!#TgT!s+$!#T_9!#T<$!#T33wf!|b+!{2$!#Sq-Q1wf!s@%!#SnZS6o!#Sq'!{:&!|l&e!#Sq-A!#Sq_!$#I1!#Sl%i!%M=/3eQ!|l,v!|l4d!|lu!#_90!s<'6J!|d/!|f%!#_H~!#_HH4@!#VT$p!|t[pQ!|f%q!|f~!|f+p!|fIq!|fyQ!{9-v!{9=@!{9yv!{9:y!{94g!{9{!#9,$!#8g,!{@&!#gn+!{K%T!#C]%!{A~!{ADR!{A+r!{A[r!#97,!s{%4O2O3O3S6s!{T~!{T+r!{TIs!{T~!{T&y!{T0f!#dZl!{T<!%\f&2f!{T1{!{T4o!{Ta!{Q5!$EM+!{a/[f3Q5YO4f3Q!$EVH!{D~Q1RQ!#oy&t!{D[t!$C\&nO2O3S6u!{9~!{9+t!{9Iu!#oS;i!{9X!#AI0!$BU$!$BL0n!#A?+!$B'-n!$B'Y!|F&!&Kv+!$B'%=!$B'&!|<q!%dL&2n!|<0!%b{'!|=-v!#@~{!#A254Q5Z!#Jl3!#97?!#z#,V!#9<~!#9<H2]O2S6v!|q[v!#BF+!$P8$O3S6w!|v~!|v+v!|vIw!#KG~!#KG+!zL%3s!#y$+!$Lo$!s?%f2f4!s>%4!}C$f3O2S6x!}E5!sM$!}D&!#xF[2u!{},!}N,;!#:dw!%m3+2u!}O1q!}O5r!}Od!#KRD5!s6:6Kf2!#Kb-O4!sQ,!sm9SQ1Af5O2!sP$5\!sW/!sK+5Z!}x~!}xJ6AO2S6y!}x[y!#u/&!}~%TO2!~x'm!#D9&z!~-~!~-+y!~-IzQ!$+SP!$<;%!~FUi2L4__x!s@%L!~T:!$<`,!~?+!$<V%!~W%4f!%lX$f5!#Vv$27f1f!#^j'Q5!$<{,4!$<s%{!$XC$!s^$!~t$5Q6xO2Q6{!~u$8!~uRL!~{2q!~x/Q2@Q2?!~~$<O9!~~w!%yo-3ep+02eOOQ4}Q51Q54p+02Y!s4$2Q53p+02Up+02!#Mt%O4i2M3A0!#4g$Mi2N3A0!tn%Ni2O3A0!$Lr$Oi2P3A0!$?2$Pi2Q3A0!#d^$Qi2R3A0!xY%Ri2S3A0!xl%Si2T3A0!$Zd$Ti2U3HFM!s3$Ui2V4Wlbs!s4$Vi2W3HIN!uN$Wi2X4HOUT!s4$X!#lg$n20010!s#$12!s/&!sF$>i2Y5Hstrm!s5$Y!sU+1!sU;Z3HPB!s3$Z!sSE[3HHD!s3$[!sSE\3HPV!s3$\!sSE]2HW!s2$]!sRE^2HS!s2$^!sRE_3Hsp!s3$_!sS?!$^n$`3Hol!sS$`i2a3Hao!s3$a!w;Eb4Eout!s4$b!sTEc3E!$_~%c!u8Ed2Lh!s2$d!sREe2L!uc%e!sREf2Lw!s2$f!v7Eg2HC!sR$gi2h3HGR!s3$hi2i2MF!s2$i!t?Ej3HAG!s3$j!sSEk3HR!z$%k!sSEl3HR!tn%l!sSC!wcEm2Z!xe%m!sREn2Zi!s2$n!sREo2Zs!s2$o!sREp2C!xb%p!usEq2C!xb%q!sREr2C!xb%r!xbEs3_H!$kL$si2t4Epb!|%%t!t5Eu3_H!#z9$u!sSEv3_H!$lN$v!sSEw3_H!s3%w!sSEx2_H!s2$x!sR'1!ud<y4HGR!s`%yi2z2MP!s2$z!t4E{2M!#4<${!sRE|4Hag!|?%|!sTC!s+$K!szE}5Hlen!yq%}!sUE~3Har!s3$~!sSD303HscpB0130!vaD314Elb!tV$31i323Eh!s3%2!{VD333Ew!sS%3!sSE42HR!sR$4!sRE52HB!sR$5!u6+0!u6;64HGR'!sT$6i373HF!uq%7i383Hag!s3$8i393HDI!s3$9i3:2!sL&:i3;1X!s1$;i3<2m!sp%<i3=1m!s1$=i3>2m!{Q$3>o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition psm_st (X : deflate_state) (c1 c2 : Z) : deflate_state :=
  let p0 := ds_pending X in
  let pb1 := arr_set (ds_pending_buf X) p0 (wrap8 c1) in
  set_pending_buf (set_pending (set_pending_buf (set_pending X (p0 + 1)) pb1) (p0 + 2)) (arr_set pb1 (p0 + 1) (wrap8 c2)).

Lemma psm_blk : forall regs m1 m X b c1 c2 (ra' : word),
  DI m1 m X -> HREGS regs -> getr regs 10 = zw S -> getr regs 11 = zw b -> getr regs 1 = ra' -> ret_ok ra' ->
  0 <= b < 2 ^ 16 -> 0 <= ds_pending X -> ds_pending X + 2 <= PBL ->
  c1 mod 2 ^ 8 = (b / 2 ^ 8) mod 2 ^ 8 -> c2 mod 2 ^ 8 = b mod 2 ^ 8 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_putShortMSB) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (psm_st X c1 c2)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_3 ()) [] "#3htp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4g01eUg000SS10g00AGS11g0011S12g001VS13O1O1S14O1S15g0000S16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g002;S1>Q!ss&!sU$?O1S1@O1S1ApB1!t9$BQ1Bg002]S1Cg00:1S1DQ!s%&<g005BS1Ep,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006KS1Fg007ZS1Gf6f5f4O<g01fAS1H!s],5flush!s[$f8O5g00>>S1I!t=$1gLS1Jf9g01hMS1KQ!v1$=GS1L!uw$!vD$MO1S1Ng01i0S1Og01iLS1PQ15Q1NO2dO3O2g01ioS1Qp,1SO1O3Q!t-$Q1Jf:Q!s|$Q1LQ11!sw&RO1S1SQ1OQ!sm&S!sm&Q1Qf6!sf1;!sf-3O1!s[-!s7%!s`&f4O3g01k3f5O1g00;WS1Tg00<2S1Ug011XS1Vf9O2S1Wg00<kS1X!um$3IS1YQ!ue&!x^&Z!s6$9O1S1[O2S1\O2O2Q1UQ1Vg01l3S1]f;O1!s:$g00mCS1^Q1]f<O1Q1ZO2g00C5S1_g00CRS1`!w|$O1!s|$!yb$aO2S1bO2!u]$Dg01mNS1cf;Q1YQ!tL&!yV$dO2S1eO2S1fQ1cg01mnS1gf<Q1eO2!s'$!vI&DQ!sH$f=!s;&f:Q!y\HQ1FQ1GfAf@f?O<Q!vQ$?:S1hg00@;S1i!v8'!s%+1!|671!s/11!vh+jO1S1kO1S1lO1!s$,S1mO1S1n!s:/O1S1o!t=71Q!sO5p!tf:1Q1m!sR1O1S1qg00Al!uy=O6S1r!vF1Q1bfAf@O;!v2%E1S1s!vnMBfAg00F:S1tf@!zN$GTS1u!s2&HlS1v!s2&JDS1wf@O1O?Q1T!x~'0K\S1xf@O1Q1x!yT&O3!sG/M6S1y!sG%y!sG-!xy%`!s?%!z6'O3O2O2!}[$nKS1zQ1=!s%$zQ1B!s%$Tg01neS1{Q1ig01ohS1|p,2fxfF!}4$;!w4-1!s%12!s+4!s%+!xq&}O1S1~O1S20!w`3!wj-21Q1OO3S22fDg020iS23O5Q!tV'1f?f0Q23O5!u}&!{CNEf0g0224S24fC!xC$3!{Q$Q!#5{:1O5S25Q16Q15O1S26Q1Ig01HkS27g023IS28f0g01TPS29Q26!#4Q&N!u:&:Q!s=0!vZ%jO1S2;O!u^%!sG4k!s?;2Q!v`$2<!sG;~!s?&g01;XS2=Q26!xa$!s$&S2>O2g024PS2?O3S2@!#6Z+3f1O2S2AQ1JfH!s2%BO3!#:H$i201rpB1120!yT%i211MpB0121O2i221R!s3$2O2f0Q1hQ1iQ1oQ1pQ1qQ!|\7CfB!|\$Q!|WOEfDQ1tfCO1Q1u!s,%v!s,%wfC!|C0Q1x!s?%!|>6Q1y!sB%!|97C!|97!tvSFfEQ1tfD!tv%!s,$v!s,%wfD!tv4D!tv>D!tv;D!tv5Q!~&7Q!}}$!|H+JQ22fHQ!|\2C!|\\If0Q24f!wa$!|W'25Q26Q!yp+!yg%Lf1O2!yd'!y_/!yZ'!yU/!w1NHfGQ1tfF!w1%!s,$v!s,%wfF!w14G!w1>G!w1;G!w17!s{-H!s{>H!s{;H!s{3!x+GNQ22fL!x+3G!x+\M!x+%KfIfH!x+@P!x+O!v6'J!v6>K!v6;K!v65!s]-L!s];L!s]1!vkGRQ22fP!vk3K!vk\Q!vk%OfMfL!vk@T!vkUyfN!up;O!up1g00NS!#6|CQfPf=!#Ch&OXS2C!sY/fQ!sR'fPO8!sK%PcS2DQ1i!sB%fPO4!s>%QmS2EfPO1!s5%SDS2F!sM'p!sM,8jS2G!tY+fQ!v}$g00TMS2H!sz%g00UQS2I!w@%2HfQg00VYS2Jp,1pO1Q1bO3!#M+$=eS2K!uy$A!sw&0O1g00>XS2LQ1@O1S2MO3O1S2NQ!sP'fSf1O1Q!s?%!#:t&31x!wH$!#87%!s$'!tP$!v21R!v2+Q!v2$Q!v,%!s=$fQ!u^$Q2EfQ!v$$Q!u{%R!sV&!sC%!uv-R!u[+!sf$Q!ul-RQ!ug3Q!u;/T!u;4!u65!{dGWQ22fU!{d3P!{d\V!{d%TfRfQ!{d@Y!{dN!wI2T!wI+S!wI/U!wI$T!wI+T!wI/U!sV$T!wI5U!w8+U!wI3U!wIAW!wIH!tl'V!tl$U!tl+U!tl/V!tl$U!tl5V!t[+V!tl3V!tlAX!tlD!y5G[Q22fY!y53T!y5\Z!y5%XfVfU!y5@]!y5O!w#$X!w#$W!w#+X!w#/Y!w#$X!w#5Y!vn+Y!w#3Y!w#A[!w#F!tW$Y!tW/Z!tW$Y!tW5Z!tF+Z!tW3Z!tWA\!tWB!xVG_Q22f]!xV3X!xV\^!xV%\fZfY!xV@a!xVOEf[!vj/]!vj$\!vj5]!vY+]!vj3]!vjA_!vjD!tK'^!tK$]!tK5^!t:+^!tK3^!tKA`!tK@!x5GcQ22fa!x53\!x5\b!x5%`f^f]!x5@e!x5O!v^$`!v^$_!v^5a!vM+a!v^3a!v^Ac!v^B!t61b!s}+b!t63b!t6Ad!t6>!wlGgQ22fe!wl3`!wl\f!wl%dfbfa!wl@i!wlO!vI-d!v8+e!vI3e!vIAg!vI@!sh$f!sy3f!syAh!sy<!wBGkQ22fi!wB3d!wB\j!wB%hfffe!wB@m!wBOHfh!v43i!v4Ak!v4>!sf$j!sfAl!sf:!vrGoQ22fm!vr3h!vr\n!vr%lfjfi!vr@q!vrQl!uyAo!uy:fV!#W0OofnQ1tfmO1Q1u!s,%v!s,%wfm!#W0%g00WfS2OQ1ifog00]jS2P!ti'!#o$$g00XiS2Qg00YHS2R!s8$\XS2SQ1DQ1tfnO1O2g00YgS2T!s:/O7!vO$!t'+_2S2U!t''ZQ2Q!s%$R!#e7$VQ!sw&u!sc%Q!sr&u!sr9`8S2W!sr-!se+v!se1v!se-g00a>S2X!sj'bIS2Y!sj%!v`&1SQ1w!sX$6!sV%cOS2Z!sV$!sH$!sD'!#PS%dXS2[!sA23!sA%elS2\!wrMpfo!sg'<g00g9S2]!sK$!vk&!u~&!uF&!sQ'5O!#Ci'!#3{HtQ22fr!|/3m!|/\s!|/%qfofn!|/@v!|/O!xS$qQ!zG3!yD'!xX'tfp!xX/!s5&!y?/rQ!z-0!yy-q!yy1q!s`6!yt:!s`0v!s`0X!s`&!yj7q!yj&Q!ye%r!yJ+q!ye&Q2[!s<2!#6o$!y[Nsfr!sb'<Q!yV-q!yV%!s,$!u$$!sL'!yV2!us's!vU<r!vU1r!vU3s!vU<!s`0v!s`0X!s`&!vU7r!vU1s!v?+r!vU-!s<1!vUTtfs!sb'!vU0r!vU%!s,$!u$$!sL'5!}'QxQ22fv!}'3q!}'\w!}'%ufsfr!}'@z!}'Tu!xh<t!xh1t!xh3v!xh<u!xh1u!xh3v!xh9u!xh1v!xR+u!xh-!s<1!xhTwfv!sb'!xh0u!xh%!s,$!u$$!sL'5!|=7w!uq<v!uq1v!uq3w!uq9v!uq1w!u[+v!uq-!s<1!uqTxfw!sb'!uq0v!uq%!s,$!u$$!sL'5!{YO|Q22fz!{Y3u!{Y\{!{Y%yfwfv!{Y@~!{YTy!x+<x!x+1x!x+3z!x+9y!x+1z!wn+y!x+-!s<1!x+T{fz!sb'!x+0y!x+%!s,$v!s,%!sL%5!zu0!u5${!u59z!u51{!tw+z!u5-!s<1!u5T|f{!sb'!u50z!u5%!s,$v!s,%!sL%5!z9Lp+01AQ22f~!z<3y!z<[p+01@!z?%}f{fz!z??p+01C!zBO!wQ$}!wQ9|!wQ1~!w;+}!wQ-!s<1!wQS!uR%~!se'!wT0}!wT%!s,$v!s,%!sL%5!ya-ZQ1i!sk$!tU+~!tk,!s?5!tnWA!sm$!sh'!tq0~!tq%!s,$v!s,%!sL%5!yENEQ22!w~$!yH3}!yH_D!yH$p+01B!w'&!yNCG!yNO!w>'B!v}'!vH$!wA1C!sB/B!wDZD!v9%!sk,!wG/!s:&Q1u!s0+v!s0+!sX+5!yD+!te$D!te/C!teZE!sp$!sk-!te3C!te+C!te+C!te+C!te%!y8JI!y8&G!y82!uW$!y;_H!y;+Fp!w2+!y>CK!y>O!w8$F!w8/E!w8ZH!ux%!sk%F!w86F!w8+F!w8+F!w8+F!w8'!tGTI!tL$!sm&G!tG6G!tG+G!tG+G!tG+GO1O5!xWJM!xW&K!xW6F!xW_L!xW+!x1$!vj%!xWCO!xWO!vrQK!tY$!v@&I!vr$1Tg00hCS2^!sG$O1Q1T!sz&!s6+Q2Gg00iRS2_!t1@!t#&JO1O8!uu$!si%!z5%!us$Kg00<NS2`!s\'O2S2aQ1FO!#^M2p+01M!#jo@!x}1K!x}+K!x}+K!x}+K!x}NQ!x}&O!x}6J!x}_P!x}+N!v=/!x}AS!x}K!sH%f0Q!x9%M!x92N!x9'Q!x4IM!x4'O!sd%!x4-NQ!wz=P!#okB!t`,O!t`RN!t`'P!sd%!t`-O!t`>Q!#lr>!yZ1O!yZ+O!yZ+O!yZ+O!yZNU!yZ&S!yZ6N!yZ_T!yZ+R!v%/!yZAW!yZS!wk,Q!wkRQ!wk'S!tr$!wk/R!wk>T!#q_B!tNKR!tN'T!tS$!tN/S!tN>U!#n~<!y91S!y9+S!y9+S!y9+S!y9NY!y9&W!y96R!y9_X!y9+V!v#/!y9A[!#3mT!wYKT!wY'!t]$U!wY/V!wY>X!#sYA!vZ&!sf<Y!#sY:!x?1W!x?+W!x?+W!x?+W!x?N]!x?&[!x?6V!x?_\!x?+Z!v7$!tg%!x?B_!x?U!vq$Y!vq>\!vqIZ!vq+Z!vq+Z!vq+ZO1O5f0!sZ2[!sZ+[!sZ+[!sZ+[!wM%!$Gi&!#ly&!tb$O1O2Q1_Q1Z!$Hu,2S2!$&?%!sX0u!sX-!$II6!#[L&!sM-y!sM2g00j\S2cg00kjS2d!tp&\O!v9$!s5$!sW&1S2e!t'/1^g00m`S2fg00n@S2g!$^4$n`S2h!sm/O2O1S2ig010;S2j!sA/S2kO2Q1^Q2fQ!sf$Q!sa%!tA'O2S2lO1S2mQ!s_%!s?/n!t\&UQ1VQ!so%UQ2mQ2i!y0%O!#YeNb!{T&`!{T6[!{T_a!{T+_p+01]!ur%!{TBd!#G[M!yZ5^!#a&$!yH<_!yHI_!yH9Q2cQ!y>+_!y>%!y/2!x=3!sO'!xx%oQ!xs+!s<$S2pO2Q!x=2p!x=,o!x=1!uH7`!uHI`!uHF`!uHK`!uH,q!uH,!s<$S2r!uH5r!uH,q!z]Tf!z]&d!z]6_!z]_e!z]+cp+01a!u:%!z]Bh!z][!ws$b!wsIc!wsFc!wsKc!ws,s!ws,!s<$S2t!ws5t!ws,s!z;>!tw$d!twFd!twKd!tw,u!tw,!s<$S2v!tw5v!tw,u!yjRj!yj&h!yj6c!yj_i!yj+gp+01e!u8%!yjBl!yj[!wJ$f!wJFg!wJKg!wJ,w!wJ,!s<$S2x!wJ5x!wJ,w!yA2!tN/h!tNKh!tN,y!tN,!s<$S2z!tN5z!tN,y!xpPn!xp&l!xp6g!xp_m!xp+kp+0!#fc$h!xpB20!xpQ!vy/j!vyKk!vy,{!vy,!s<$S2|!vy5|!vy,{!~b3!t/8l!t/,}!t/,!s<$S2~!t/5~!t/,}!x$M22!x$%20!x$6k!x$^21!x$+o!x7$!u4%!x$B4!}rT!vZ8n!vZ'!vW,!s9&!vT3!sE'o!sE&!v`&!sx4!sF&!s&$2!sf5!${4%!sf<!sF'!sJ%!w_H6!w_&4!w_6o!w__5!w_'23!wn$!tm%!w_B8!w_O!v912!v9B3!v9,g01]FS30!#7;,t!uz$!sg%D!$$3$!v<&!$:n9f0!$:a'!ud$!t&$7i241z!tr$4frQ2bfEO6!st,5!$;d=b!su0!tX$O7Q!tr0u!t7+!tr07!$2]1!th,!sW$6!sq%!tc&o!#@V+fB!tj/6!$3K2!sN+!st05!tg7v!t6+!tg08!$'k1!tg,!sW$7!tg0l!#;S+f?!tg/7!$+Y2!sN+!st0!u]&g0126!zfC!%&v'ra!zs/,2HH!z]%!}/&F!sD$!yj$!sN&!%5`'1Q20O1S31O1S32O2S33O2S34O2S35!si-Vp,1SO2S36!s5$!$Zr$!%3,;!s+%RO1S37!zm$!s$0S38O2Q!t7%9O2S3:!t7'X!{p$!yr&!{j%1^!z',2b!s^&O2S3;!tl/!xc+!s[,U!s[7<!s[1W!s[3!wh+!#U^$!#@e'2!sj-=!sj1!$Mb%O2S3>!sm'!$Mv,!u_'?O2S3@!sa1Y!sa,A!sa'Y!|g-!vw'2<!vW'BO1S3CO2S3D!s~&EO2S3F!s~/g013fS3G!y@$!uS-!s8+Q2nO2S3H!uH+I!sb/4lS3J!sb+S3K!w]$^Q!s;+!|<&2e!v40LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3S!#8Y$35Q3S!#7|I>!#7|%<!#7|427!#7|^=!#7|';p+029!~F$!#7|B@!#7|M!u\&TQ3:Q3R!ueJB!ue&@!ue6;!ue_A!ue+?!ut$!vr$!ueCD!ueO!u\%TQ3;Q3Q!ueJF!ue&D!ue6?!ue_E!ue+C!ut$!vr$!ueCH!ueO!u\%TQ3<Q3P!ueJJ!ue&H!ue6C!ue_I!ue+!ut%!vr$!ueC!%3IN!u\&TQ3=Q3O!ueJN!ue&L!ue6G!ue_M!ue+K!ut$!vr$!ueC!%1&N!u\&TQ3@Q3N!ueJR!ue&P!ue6K!ue_Q!ue+O!ut$!vr$!ueC!%/|N!u\&TQ3FQ3M!ueJV!ue&T!ue6O!ue_U!ue+S!ut$!vr$!ueCX!ueO!u\%TQ3IQ3L!ueJZ!ue&X!ue6S!ue_Y!ue+W!ut$!vr$!ueC\!ueOIQ3Lg0250!#D}d!#D7$!sN%O2S3TQ1U!s6'Q1L!%W$$3UO2S3VO!vN$B!$g[Np+02[!w4%!#J]$Y!#r+&!s0%v!s0+w!s0&!%?w$!#H2'[!$`ED!t,$O1!$Mr+!s8,!$VP,!ss&!$W58!si4u!si>!$OE8!si4v!si3X!si,!$Hl5!sT'!$Ho+!sR$!sI$!sE-!$Bm+!sB5!zk$!$7_P2\!t`%!sk,!$;S12!#wY'2!#wY'2!#wY'!sX$!$g\Rp+02`!}3&^!}36Y!}3__!}3+]p!z:+!}3Cb!}3N!xx+]!zXI\!zX4\!ym6^!zX?]!zX4]!si9!zX=]!zX4]!zX6^!zX<]!zX4^!z</]!zX1!sB4!zXW_!t`%!sk,!zX3]!zX+]!zX+]!zX+]O!$h^:!t'$!w6?^!w64^!w66_!w6?^!w64^!w66_!w6<^!w64_!vr/^!w61!sB4!w6W`!t`%!sk,!w63^!w6+^!w6+^!w6+^O!$i?Rp+02d!~f&b!~f6]!~f_c!~f+ap!yc+!~fCf!~fWa!ya?`!ya4`!ya6b!ya?a!ya4a!ya6b!ya<a!ya4b!yE/a!ya1!sB4!yaWc!t`%!sk,!ya3a!ya+a!ya+a!ya+aO!$j88!t%$!vI?b!vI4b!vI6c!vI<b!vI4c!v,/b!vI1!sB4!vIWd!t`%!sk,!vI3b!vI+b!vI+b!vI+bO!$jhPp+02h!}&&f!}&6a!}&_g!}&+ep!xt+!}&Cj!}&We!xt?d!xt4d!xt6f!xt<e!xt4f!xX/e!xt1!sB4!xtWg!t`%!sk,!xt3e!xt+e!xt+e!xt+eO!$kX6!t#$!u\<f!u\4g!u@/f!u\1!sB4!u\Wh!t`%!sk,!u\3f!u\+f!u\+f!u\+fO!$l#Q2l!{P&j!{P6e!{P_k!{P+!vX&!tm$!{PBn!{PO!x/'i!x/<h!x/4j!wk/i!x/1!sB4!x/Wk!vk%!sk,!x/3i!x/+i!x/+i!x/+iO!$lZ72k!tj/j!u-1!sB4!u-Wl!sp$!sk-!u-3j!u-+j!u-+j!u-+jO!$loO30!z5&n!z56i!z5_o!z5+mp!wU+!z5B32!z5O!wY'm!w=/l!wY1n!sB/m!wYZo!v?%!sk,!wY3m!wY+m!wY+m!wY+mO!$lu22o!te/n!teY30!sp$!sk-!te3n!te+n!te+n!te+!%;K%!y>J4!y>%32!y>6m!y>^33!y>'31!w2,!y>C6!y>O[!t'%!w8,30!w8Z3!ux%!sk%1!w8531!w8'!s0%v!s0+!sX+!$luW3!v>$3!sm&2!tG62!tG+2!tG+2!tG+2!$TnL38!xW&6!xW531!xW_7!xW+5p!vj+!xWC:!xWO!vrQ6!tY$!v@&4!$lu%!$g]$36O!$g]/!s6&!$[3K35!$[3%37!sd%!z'%H!vv&!$VX:38!$lYM!tb%u!s0+v!s0+w!s0&!xaL<!xa&:!xa65!xa_;!xa+9!v'/!xaA>!xaK!sH%f!$lY%38!wz29!wzR8!wz':!sd%!wz-9!wz>;!$lYK3:!t`R9!t`';!sd%!t`-:!t`><!$lYK!t`%u!s0+v!s0+w!s0&!yZL@!yZ&>!yZ69!yZ_?!yZ+=!v%/!yZAB!yZS!wk,<!wkR<!wk'>!tr$!wk/=!wk>?!$lYi3=!tN'?!tS$!tN/>!tN>@!$lYI3>!y9+>!y9+>!y9+>!y9ND!y9&B!y96=!y9_C!y9+A!v#/!y9AF!#3mT!wYK?!wY'!w0%!wY/A!wY>C!$lYD3B!sf>D!$hfG3!%3z'3!%3z'3!%3z'3B!x?NH!x?&F!x?6A!x?_G!x?+E!v7$!tg%!x?BJ!x?U!vq$D!vq>G!vqIE!vq+E!vq+E!vq+EO1O5g026@S3W!u~C!#{L=!%a'&!s%%VO1S3XO1S3YO1S3ZO1S3[g01LES3\g01M0S3]Q3[!sV&3[O1S3^O1S3_O2Q1XQ1L!&EO$3`Q1dO2S3ag01MHS3bg01MmS3cQ1DQ3]Q2fQ1Xg01NLS3dQ3[Q3`g01:7S3e!sH$`O2Q3_Q1dQ!s7%!st%fO<g017jS3g!$Iz13F!$Iz$S3hO1!$?3&fQ3hO1O2Q3gQ2lO1S3i!sA'mO2S3jg018OS3kQ1ZQ!$Cq$l!$BP%1ZO2S3m!sU&32!uU&VQ33!x['S3n!s/'o!sN&!s\%pg0197S3qg019SS3r!t,%f1O3pB0000i252Ha!yQ$5S3sQ3pQ3q!t9'!t-+!y+$5S3tQ!to%!uy%uQ!td+!s7%v!u$'e!tg,w!s/'x!t&&!tR%1d!tR,!tL'y!tL01eO2S3z!tO1{g027OS3|p+03I!&Ub%UQ1V!s6$O2Q3z!se'cp+03K!&Uk$!u=,000Q!sd%!sA%S3}!sg,K!sg5M!sg6S3~!u~'[O2S40!u~-[!wd+1\!u{+4!|k&S42!u{1[!u{443!u{1\!wI244!u5&O!us2O!u25Q!us9Q1gp+03P!uv%45!so-Q45!sm1!sR&R!sR&6!sx6g028@S47!t@,!tc,QO2S48!sw-!st$S!sl6f4Q3eg01:Qg01;7!{$'O2Q3meS49O1S4:Q41f9Q!s3%;Q3wf<!s3&<Q3nQ2=g01<8S4=O1g01<dS4>Q!s3&>@S4?Q1D!s3%^S4@!s3'BNS4Ag01?`S4B!s;'@KS4Cg01@jS4DQ4Dg01AJS4Eg01C2S4F!&]P$DcS4G!#3%&S4Hg01FMS4IQ!s<%!{z$4JO4g01EmS4KO7g01GWQ!t6&Q4EO2S4Lg01H9f0f2Q3eQ27g01IKS4MO2S4NQ1I!s9&kf0f2O2Q4MO3dg01JW!t2$Vf1O3O4S4Oi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q3af0i297__arith!s<$9i2:7__sat22!s7$:i2;!s7&0!s7$;i2<!s7%16!s7$<i2=!s7&!sY%=i2>!s7&3!s7$>i2?!s7&4!s7$?i2@!s7&5!s7$@!sp'A!s=&7!s7$Ai2B!s7&8!s7$Bi2C!s7&9!s7$C!tb'D!ts&1!s7$D!u2'E5cstr!u0%Ei2F4cstr!s4$FO4O>Q2H!#:H$g0291S4P!vq$Dg01P5S4Qg01PQS4R!s<%O2S4SQ3[g029NQ1F!#:|$2sp!#;%0O6S4Tg01RDS4U!s`%!{3$VO4S4!s'$WO3g02:ZS4X!sF&4WO3!#=6$1TQ1U!#h5'g017@S4YQ1;f0O2S4Z!#3d$4ZQ3DO2O2S4[f4f1f2f1!sG%\O2i2G2HxpB012G!s+$!t#$4[!#>7/J!#>70!sQ$1123Q!#=X`3^Q3\Q3]!s/$!#<v,}O1S4]!{x&^Q3bQ!#<l0Q3dQ3^Q4]!#<Q%4]!#<b+fO<Q!#<R4H!#<R%4_!#<R-4!$}3$3iQ3jQ3lQ3oQ3sQ3tQ3uQ3xQ3yQ3{Q3}Q3~!#6D%M!#4_1M!#6D4O!#6D640Q42Q43Q!#76'!#5Q%!#5D/c!#5D:Q3|Q!#6K%!#6w&6!#6w7T!sJ&!tP67!t',!u6,S!sl0!si$U!sd8:Q41Q4;Q3wQ!#6<&Q4=O1Q!#62%Q!#6,%Q!#6$%Q4A!#4f+CQ4D!s%$EQ4F!wv$G!w|+4IQ4JO4Q4KO7Q4LQ4O!|~$!#33$!~6%8Q4^f!}K%!}}%:!}}%!~d%!s+$=!s+$>!s+$?!s+$@!sD-A!s+$B!s+$C!sb-D!st-E!s+$!~E1Q!~@'Q4QQ4S!z1$TQ!}L%`O3Q!}G,`!}G1!$Z;+!}9/H!}9%af6f1Q4\!#HP%!}'/a!}'0L!}':g02;7!|y3HPO4!#?0$p,1SO2g02<C!sK=!$]E,g02=R!sP83Kg02>_!sl9!$`o%g02?lS4!$,R$!|\$1XQ!s5+!$bz,:O1S4cO2S4dO2!tD$A5!t$CBBS4e!t$1!s5'Q!sm+CJ!#41Rp,2HFO:g01XbS4f!{e$^Q!%PN'!$d649!$cw/4gO2S4hQ4gO2!sT4!s%5:!$d`2!sk%iO1S4j!}C&!skD!s%$3B!sq7!s$%Q4h!v-&DYQ1F!v'/!#9j3p,2HLO8!z$$DQ1cp,1S!#6k%kQ1VO3g02Ei!slS!$ct,!sq$l!sq'G<!sqL!zY%!$e[+4mg02HM!sfQ!$d[,p+03N!&n|:p+03WO!%>@'<!#S?%X!&mH&d!&nb$4nO2Q!&}F-!sU:Z!sU&o!sU$!ye+!{Z%pO1S4q!sd>!&~2$7O1S4rO1S4s!st&t!st&!}e'1S4uO3!sj<2Q!se%vO1S4w!sj&x!u7&!$OQ%!&j1Lp+03[!#W|%Y!#W|5T!#W|^Z!#W|'Xp+03Vp+03U!#W|B!&RaN!vB/ZQ!x5B[Q!x#$!wj7[Q!wL$!w>4[Q!vx<!sg1\!t&=\!t&:\!t&9!wzJ_!wz&]!wz6X!wz_^!wz+\!vt$p+03Y!wzCa!wzZ^!vU=_!vU:_!vU;!se1`!se:`!se7!w:Jc!w:&a!w:6\!w:_b!w:+`!v4$p+03]!w:Ce!w:Zb!v8:c!v87g0161!u%&3HWFO!%+K'!'3H&!&kB'2S4yQ1X!s8,Q!'2I$g02I!ya$c!u~++03bp+03>O5g02JjS4z!$-X$3c!$zI4M!#<=&{O2S4|Q3_Q1]!si$!#bD%Klp+03d!t+/cp+03?O5Q!t#+d!t#+[O2S4}Q3_!#9|+5g01K6!#c/bRO1Q3Z!#L]%!s7,O!#Lb'3O1Q3UO2S4~!#L_8!s['!sS+!#b<$!'7B&S50!t/$U!s?&!sr$51!#L|7!%@m%S52O1S53!#M#+52!s>%4!#M&&|!#>Z+55Q36Q3v!#KH&k!#JB0S56!#MY<|p+03h!#[\$57!#KF+h!#MV4j!#KF5S58!sj&!sD%S59!sj,j!sj5l!sj8:!#NE0kQ1Z!#=4$5;!#_x+4c!wY&VQ4d!sh'S5<!s/'=!#_x/4c!#_x35>!#_x/!sk,!#_x%5?!uA%40!uA&@!uA+40!uA44!#O36S5A!#_~'41!sm&B!s-&C!se&5B!#P0643!#P0:S5D!#P3$!tA&S5E!tg,2!#P6344!sL&F!sm3GQ3|!#D:15HQ3A!yQ-l!sZ3If5!#`%$5JQ5<f8!s3&KQ41f=!s3&LQ3wf@!s3&M!#Q:i!|M-NQ!#_q'!|J%O!#QMC~!#QM&i2H!#\@$3!#]k$Hi2I!s7&!sH%Ii2J!#\b%!sj%Ji2K!s7&!#]|$K!#QU:i2L!sO&!#^^$L!sU%i2M!s=&!#^S$M!s}'N!s=&!tt%Ni2O!s7&!#^S$Oi2P!s7&!#ST$P!to'Q!u$&!#^S$Q!s+$Hi2R!s=&!tL%R!s+$!#S4'!#Z^&ZQ2QQ3_O1S5P!|O%3UQ4sO2S5Q!#Z^9ZQ3UQ51Q5PQ4s!#Zg&sO2O<Q53Q!#41'55Q!#3`=57Q58Q59Q!~<25;Q5=Q5>Q5?Q5@Q5AQ5CQ5DQ5EQ5GQ5HQ5IQ!z&$Q!y{$Q!yt$Q!ymf5O!y],!uD$!yZB5Q!#X%/H!wS%!x:%!s+$!y-<!s+$L!sJ-M!s\-N!s+$!t?%P!sz-!xD&!s+$!x92O@g01Nn!#X:%!#9d%g01Q1!#cD?5RQ4VO4!#Xq&ZQ!s7&O2g02M>S5Sg02M_S5Tg02NgS5U!#<c%fg02OmS5!#8W$g02Q1S5WQ1DQ29Q1Dp,1S!s0%Q4p!s9'!$tK%!s=%!#3j'!sC%+03d!s@'J!s@/!#>P%eO1Q2=!w~$!'=J+O3O3g02QNS5X!s0$RUS5Yg02SXS5ZO4S5[O3S5\g02T\S5]Q2?g02Udg02VV!#Nt&3O1O1g02W^S5^!#z50!s%[5PO1S5!|^$`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO2S5wg02XfS5xQ1VO1O4S5yQ29Q!x1$YnS5zQ5vQ4{Q3_Q!ug8!sq%{O1S5|O1S5}O1S5~O1S60O1S61O1S62O4S63!s}%Q!sx%1[!sx&!sM%4O4S65!sH'!wA&[6S66g02[hS67Q64Q62O2S68Q!sU%9!sU2]0S6:g02]bS6;g02^jS6<Q!uO&Q64O2S6=Q6<Q68!s<$!#8]%1S6>O2S6?O2S6@Q!v#,6A!t//Q6:Q64!sE/B!vF+`2g02a:S6C!uQ&!#F3'2;!#F3%6DO3S6EQ6CQ68Q1V!tM+3S6FO2S6G!t;16Q67!s%$2!u0&HQ!tu%I!ut&J!tk4;Q!uU&I!sQ&KO2S6L!u%/M!s[&!u2-b@!xF'!&d@$6NO1S6OQ2=Q5T!tn%PO3S6QO3S6RO3S6SO3S6TO3S6UO3S6VO3S6WO3S6XO3S6YfDQ1IQ1Dg02cHS6ZQ5[Q5wO2Q!s1&!t\&2S6[O3eQ!#3&+!sD$yO4eQ5S!uP$\Q63Q6Xg02dLS6\!sN+!#Ir-eO1!s0,f2g02eVS6]!~i11!ta&!s9&fO1f0O3pB0124!#GY5e!#GY%6^O1S6_!#GY+6^!s>%`!#:NG!#FD$i!#Ar$6a!#FD+i!#FD4k!#C+66b!sj&!sD%S6c!sj,k!sj5m!sj8d!#;r;!#Eq$!#E&%6e!#D0+1!#Eq43!t&8f!#Eq+!#Dw%6g!s-&h!se&6g!#Eq15F!sq8i!#Eg%!t7%S6j!t],3O2S6k!#Ej2!$$&$S6lO2S6m!ss1n!#>4A1D!#>72g01=bS6oQ1Df!xQ$p!#>AGg01D@S6q!yr$!tv$rg02f4S6sQ6r!#>NAi2S4__x1!zF$SS6t!zf+f0!z^%1!s>$uf0!zw%4;O1O!#C8$!#?$~!#?$EQ1c!|m/!#lg$_Q1dQ2f!#DI$6vO2S6wO2S6xO2g02f[S6y!s[-6xQ3\!#VB&V!s?,O2S6zQ1X!sQ0O2S6{!#Vq$!sC3!tK/1dO2S6|O2S6}O2S6~!tH$g>S70Q6zQ6{!s+$~g02ggS71!s4$zQ3ep-0Q6zO2O3Q3bQ!#}/%X!wO$!#qh&!#r]%g02hMS72Q1X!#|F$O1i2T1y!sM$T!sS%S73!#4K6!#Ts&!u_,Q6xQ6}g02hkS74!tF'!s%/Y!tR0!s19Y!sS&!t,$g02iQS75!t|+j4S76Q1Y!t|&4O2i2U1m!sc$Ui2V1n!s1$V!vc$Z!tr'ZO2Q6wQ6|Q!tf9_!tfF_!tf/Q!ta'Q76Q1_!t\,!tW%!tR'd!#}m$Q6vQ1dg02jXS77!#Jo%!s%%2fQ2f!tA:3c!t;&2ff0O!#^7&3S78!#~o,S79OBOBS7:O<O6Q6_Q!#7uI6aQ6bQ6cQ!#6Q=6eQ6fQ6hQ6iQ6jQ6n!#Vy%!zR$7!#Vy,6|!#Vy'6}!#Vy'7!#Vy&7!#Vy06|!#Vy37!#Vy0!sk,!#Vy%7?!#5Z$f2!#SL$7@Q7<Q5KQ5<f;!s9&AQ41Q5MQ3wfC!s9&BQ3np-0!s%+!xk7DQ29Q4=g01U0S7Cg01U\S7!z-%1VES7E!xe$^O2S7FQ!s?$Q!s:&ZO2S7G!s:1XO2S7H!s4&2RO2S7IO3S7JO3S7KO3g01VnS7LO2!#7[&O3!#7]-DS7M!su$!s+$!#O#%f2Q!s<77Q!#81$6O2S7NO4S7Of7!sD'O4S7PO4f1!sa0!sg95O2S7QO4f7!sM0!sC%7O2S7Rf4!t#,!t3/O4f3!s4/Q!$9#+?<S7S!#9d7!s=:!#XDFVO2S7Tg01EFS7UQ!#:K%!'qM%2S7V!#:E%S7WQ2LQ4DO1!t=X7TQ7Ug01ZcS7X!tN-!xb$YQ1?O3!t8+Z!t8+!syE!u$'1Q4!&o0$!sk%O8S7[O8S7\!u+c4I!t1,2;!v3%]!#=R&!t&Ag01AjS7^!vLZ!tF'l!uL+S7_g01X>S7`!sc7f9O6S7aO7S7b!umC!td:!t#::O6S7c!#@{BG4S7d!u5$]g01^oS7e!{]$!v]'!yj'f!xk'aO2S7gO3S7hO3Q7UQ!y1%7YQ10Q31O1O3S7i!xA'7!uJZ!y[O1M!y[-S7j!v/;;O6S7k!taE!tJA!vK$6rQ7YO3S7l!ux$h!tK+m!}#e!#E=+S7n!y%[W!u{;<O6S7oO7S7p!t&,!sk:n!t|A6rQ4I!xm-;O3S7q!xh+S7rO8!s$1!#G^:pB012Si2W4__x!#=z$Wi2X4__x!#O:$Xi2Y4__x4!s4$Yi2Z4__x5!s4$Zi2[4__x6!s4$[i2\4__x!%qz$\i2]4__p!#H`$]i2^4__p!t0%^i2_4__p!t0%_i2`4__p!t0%`!#;xD1U!$Gv$2S7s!#L8'f8O2S7t!#>2&u!s/'!$RJ%f5!#vc+V!#9K$wf9O2S7xQ1Tf;!s?$^f7Q1_f5!|y&yO!%k_&Q1TQ7wf=O2S7!t>%^f5!#74%{Q1_f7!sY&|O2S7!$Q`%!#;_$~!sb$tfA!sl&tQ1Xf8!$6D%!#N$-!s+J12S!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`f0Q1Xp+04=Q1\O2S80Q39Q3>Q3E!#Or%!+&~$S81!#a^,!#aM%!#u&$!#z$&!sS&]p+04>O1f9f[p+01\p+01`p+020p+04!sM$2!#Q1$!#Ma$9i2a!#j9%!#l0$a!#M0,!za%!#M`$!#N+$!#N>|ai2b!tW&!#ly$b!s+$!#fW+3O6O8Q1zQ4>!'f?$82Q8!$%K'>Q82O1S83g02k=S84!#YJ%gQ1QQ1^Q6ZQ!#ez$iQ!#euaeQ!#eu=f!#eu:Q5XO3Q5YQ5ZO4S85Q5vO2S86Q4{O2O1Q3_O4g02l=S87Q82f0O2S88!$$N%Dg02l_S89f0O1Q6ZQ85Q62O2O3O2i2c2bs!}d$cO2!#\d263!#\d05Q6WQ!#\_-!#~d/!s/+f1Q!#\X$!%xE+!#\W&!sI+!#\V+!#K0~Q!#XAC6tQ6uf0!$$y+!#VF~!#VFO!v[+6xO2Q6y!s7/!#Uy%3>Q1X!sO1S8:!#4L$!sB3}O2S8;O2Q70Q3>Q8:!s+$;Q71Q3>!s%$ep-0Q3>!#UEA73!x_5!#Pm&!$?['!#Tp$Q!#PZ~!#PZ,7;Q7=Q7>Q!#OC&Q!#O<,Q!#O5,Q!#O-0Q1!#O';Q7C!#NL&!#NU'H!#N^/2VO2Q7IO3S8<!}Y$!#NH0S8=!#v;'!#Lx44O2S8>!#NK+O!#MF+Q!#M&0!#N63!#N0+!#NL/R!s]/!#Nz/8?!#Mp2S8@!#`T'!#AH:!#J\C!#H7\n!#DJJ!#Gj-7O2S8AQ7gO3S8B!#GZ%!#GG&S8C!#GJ~!#GJ%2Q1R!#GJ-8DQ7c!#G/g7f!#G/$8EQ7UQ8B!t0+F!#G/e7f!su+G!#G/]kO7S8H!sg,r!#EkN!#Ec$!#E[$!#ES$!#EK$!#EC$!#E;$!#E3$!#E'$!#D{$!}_B7vQ1TQ7~f8O2S8!&1%+f2O2S8J!#Cb%2Q7yO2S8K!&2=$8L!#D1';O!&2#%f6!#D-$8MQ7|O2S8NQ7w!sK&?O2S8O!s3%Q1Xf7!#CuV!#Co[f0Q!#C\%EQ!#CL,!#CC0!#C>+!#CM$!#<R'9!#CJA!$Zr$!#;1$!#C?~!#C??!s+$!#C4;!#C+-83Q!#Bw386Q1[!#A9'Q!#A&+Q!#@}04!#@}$!#@w;5!#@w09Q6V!#@#~!#@#E!#:'%!$0V1!#9;-2O2f1!#87-P!#7|CW!#\NH6rQ7U!#7/,VO3S8Q!#\O'!~JG!}Z'sQ1Uf1Q1^f1f2!|G0!{{+!#q}-!#Kf++03oO3S8!y=%!#Bn~!#BnGU!#}=%64O2S8S!s4'8O2S8T!yg69!yg1AQ6UQ6]Q27Q4MQ27!$c'&Dg02m\S8UQ27Q1Df0!$In+Vn010!s#$20000S8V!sJ%g02n:S8W!&AN0!#J^&O2S8X!$=%,8Y!sx<O2Q1VO3O1i2d1b!w}$d!tr&2?!tr/Q8!$KU+8V!s]+!sX%S8Z!|8~!|8G!$9bAg01\bS8[!#<-T5NQ6sQ7T!{_'6!$9x;!$%|%!w/+O3g01Y<S8\!{U%!$:>~!$:>L!x?81!x?,eS8]Q!yo8!#yv$8^!yo/_g02nWS8`Q1IQ27Q8_Q2?O!$Lw$!yC'X!~N'!s<0^O2!sZ'Y!sZ$!sJ%g02o2S8aQ!t6/!yr~!yrF!#?h>!#JF48<!#I}5b!#I}7!#qE@6Q7QO4S8cf6!s@&8>f6!#J5G6!#J50N!s]/!si1!#J22d!#94C!s=9!#E+-[O8S8e!#F3b4I!#f<,8f!#F3Z_!#f<:8O6S8gO7S8h!t&Z8DQ7aO7S8i!sgDW!t1[GQ7cO7S8j!#=JH5NQ7UQ!#=<,!#Hjm!#HdK8JQ3zQ7!%97&8k!s/'!%;_%f1O2S8mQ!#H|$7~f:O2S8n!#I-%5O2S8oQ!#em%!#4N&^f6f7O2S8p!#HDK!#H>H!#H82!#d{$:!#d{%q!#HE%!#dx$:!#dx%!'rm-1S!s@&!#@K3f6fXp+01Y!&hG&3op+040O!$|F$!$Km~!$KmH6!#8Y727!s7$_!#?j=s!#8{+Q8WQ!$sp08tQ!#8\+tQ4MO3S8uQ4!$9<%Q4mQ8u!#8:+R!se1!#H>~!#H>H!#?/2!$:K,!#5R:!#4K+8f!|wC!|2$!{l$0O2S8vQ8m!zp/!#bc,fXO2S8w!sc$!yC~!yCIS8x!yF2!y>&t!y>>yQ!yA0!sd+!#G]%@O2Q6[!sB%!#G_1A!#G_0BQ6T!y0~!y0~!y0,!#EQU6r!#EQ1!ysG8v!$@u%!#EY$Q!#ET&!y|/Q!ym~!ymN!yf-S!xx;BO4eS8z!x{-GQ6S!#mq%8^Q1DQ!%,O&p,1SQ6DO2S8{f0!#Zv&Q!#Lx-Q4}!$qr'!#n3~!#n3,!#h7Q!$7z1YO2S8|Q7I!#h+,!sX;!$85'!$P}%2!#h`5!$8++!#DQ/!#hU$P!#E#;5Q!#gg4!#DXY!#c3E8A!#C~'}!#E,/!#A|Ag01WZS8~!tFV!#X4&!$i,%8O2O3S90Q7UQ!$7j'!#fCGV!#i$04O2S91!#i$$92!#i$$!#FU'!#h}E!#j~]!#hec!#hW$9!$eP'!srB!#h#[8}Q!$2j/!x/f!~d$93O3S94!#]\+7VQ7fO3S95!x@N95Q5N!#n%%!t311[!y<%6!x=+!#j+~!#j+G!#Gi$3O2S97Q!$/Z&!#5w'f1!{@$S98f2!#5u$8!'n6$2Q7xQ1TQ97!#j-&8MQ1_f8!$/+$99O2S9:!#j-%1Wf?O2!s{,7!w4$Q1^f8f!sO$!#jq'Q9;!#V&,9<!$0_%[O2!#j[~!#j[3!#II$6Q1\O2!#IF/!%I?%!$va+!$/0-6!#II%7!$/V1f2fBp+01Up!'7p%3jp+03kp+03l!#jl&i2e!$,_$4!$#0$ei2f!s7&!$u-$fi2g!s7&!$rm$gi2h!s7&!$/k$hi2i!s7&!$-K$ii2j!s7&!ye%ji2k!s7&!yp%ki2l!s7&!$tQ$li2m!s7&!#>%$mi2n!s7%5!#\{$ni2o!s7&!tx%oi2p!s7&!tx%pi2q!s7&!tx%qi2r!s7&!tx%ri2s!s7&!tx%s!s+$!#dd'^Q8^Q1VO2g0302S9=Q8!&Sa$!%Cx'!$cC%vO2S9>!ye'Q8T!s\$!#=_+T!#=_,1^Q9>!yb+!#>u3G!#Do0JQ6R!#l9~!#l9[!#kux!#5E'6rO3Q5N!$J;'!#k}YQ1^f2f!w=$!wG'!#l26Q!#kn~!#knP!#kc+I!y68J!y61MQ6Q!#k`7Q8UQ!#k:&!#dD%1^!$6g-!#Qp+!#5@,?!s3/@!#M8;!#jc1!#k=+8ZQ!#e['!t=+e!t=<A!s3/B!#T,+9B!#ec39?!#ec69A!#ec'9@!#ec,Q8aQ!t+/!#e^~!#e^`!#e8,!#cJD!#b{g!$U1+9C!#AQC!#bAC!#azE!$KGC!#a[P!#3&$8Q!~}$S9D!#ai~!#aiD!#aQ&2O2S9EQ8IQ!#aG'4O2S9F!#aG3Q8p!{]/G!#aN~f0Q!#aA'!#a47!#p804;!#a4~!#a4~!#a4%9B!#Zt<9H!#a4-tQ!#[_38yQ!sJ0!#[=2L!#[=<M!#[=3PQ!#UR/!$|$'Q6]Q1<p+03aQ1<!t/$<Q1Qg030SS9IQ4Zg03!'A&%3O1O1S9JO2O1Q1QQ4ZO!$fo$12dg031O!sm$p+03[O2!%H5%h!,T13O3S9K!%Wo$\O6!t@+Q9I!uO'NO2S9LQ!t7,9LO1!$|t46OO4eg032Y!uL%O2O6!s$7g033:S9M!sb/!%#|%yQ6YO3O4S9NeQ9Ng034A!s?$!t7'gQ85O!%+B&6O!%$#1Q!%$9+!%$w&!%%X'!sJ,!%'#&!%+9'!%+q'!%,D+y!%$X+!s$7S9Of0O4Q!u;+gQ85Q9OO4S9PeQ9Pg01RdS9Q!vm'!wB$jQ4nO2S9R!%U|=jQ4oO2S9SQ4qO3S9T!sG6tO2S9UQ4uO3S9V!sG6xO2S9W!%Mb1S9X!sQ52:O2S9Y!t_-S9Z!sM5!yJ&S!yE$O2S9[Q1Qp!$&r%3S9\Q3qO2S9]O2S9^O2S9_O2S9`O2f?Q9QQ9TQ9`f;!s1$VQ9_f7!s1$XQ9^f6!s1$ZQ9]p+03`!s4$\Q3qp+03_Q1O!#x_$!s$%!th,!vc$!$Q0+j!$Q0bfQ!$Q0=g!$Q0H9aQ5vO2O1S9!'qJ,<Q9S!tz&9aQ5^Q5{O1S9cO2!xn19U!sL1}O1S9d!sL4W!sL1|O1S9e!sL4YQ!tQ2[!s]1~O1S9f!s]&3!'nf,O2S9geQ9geg035OQ9a!y?&9Q4RQ1Dg036WS9hO2S9iQ!%yG$9hQ1dQ5vO4Q29Q!s=0ZQ9c!s=54sQ9d!s=6wQ9e!sk6N!t&9SQ9fO4Q2=Q9i!w_1S9jO3S9keQ9kQ9!'Ao$6Q1Xp,!'PT5!s%~!s%H4iO1!s$}S9lO1S9mO1S9nO2S9oO!$>p$!%%y&4pO2S9pQ1XQ4pQ!sJ%!~&$r!sM&3T!vX$!|N&3`O2S9sO2S9t!sG'AQ1X!|a,!si%uO2S9v!t8/!|W%2S9w!#W_$3gQ4jO2S9xO2S9y!ss'!$TG0!ss%zO2S9{!u,0!}O%h!#AZ$|!%'c+hO1Q1LQ!ul%}O2S9~O2S:0!#4O$:1O2S:2O2S:3O2S:4O2S:5O2Q9QQ36Q9o!%7>5!'kl%S:6O1S:!%VY%Q2fQ:6!s>%8!%7>M!%V6$S:!%V\,l!%6R4n!%4[6::!sj&!sD%S:;!sj,n!%6:40!sj8<!%7>A!%Sz%:=!t&+44!t&5!&646S:>Q3|Q6!uX'?Q6m!%Ut57!sE&@!si8A!%76%!t/%S:B!tU,6O2S:C!%7628!sm8D!#N-CQ!#uMW!#hb=!$0Z83O6S:EO7S:!$Qb,n!#KGG]S:G!#Jr&!$Ny&0O2S:!,`k$:IQ7s!#Iq3]S:Jf0Q39!#I8%20O!#]r$!#W`~!#W`F:7Q!|6J:9Q::Q:;Q!zj>:=Q:>Q:?Q:AQ:BQ!x^~!x^8:!#SNA!#pm%!$Yv':!s'$L!#^,K!%U5'9nO2S:M!sn+N!yPI!yM+f!&3P$^f0Q!'d2+:OO2S:PQ1Xf!#6^%:Q!y_5f0Q36!y\~!y\WO4Q9QQ9rQ:5!s/$pQ9q!yp~!yp~!yp;!y0@!%[9%gO2!#vk/Q:E!#sj,!#y|Dg01C]Q!#rN-4cO2O3S:R!#d{N]!#4K/4gf0O!#dx%!#;f$`f1!%ir$:S!#e%5!yv$4!&%[&24!#4U~!#4U~!#4U~!#4U~Q!#jw+!%/n5!s]@:RQ4IQ!#4D'!#4AVf0!%#U'XQ:SQ9n!y9:!yp$!y<$O2!yC~!yCX!#4<%tQ:!s/$3TQ9s!yW~!yWFQ:GQ!#>>$!'Y+'p+01V!|k~!|k~!|k~!|k~!|k1!%r@'!|kK!#><%H!|kbU!|k&f1Q3`!#6}:T!y;~!y;[!|c&vQ:3!|c$AQ9u!|c~!|cPE!#j>+!+NZ$!u%$!|d~!|d~!|d~!|d~!$:,3CO2!${31!|w-!#GU_C!%:q+!#GE:A!x~~!x~\!|O&yQ:2!s/$wQ9x!|O~!|OO80p+04=p+043!#:1~!#:1~!#:1~!#:1~!#:1%!%G2/0!&PE$3S:T!#:DX!#J[$j!%R{,!|}TXf0!&<V%!#:L$4j!#D8<!#[N$=O2!y]~!y]X!}&&{Q:1Q9QQ3>Q9z!#:S~!#:SN?!$y&-1`!}-~!}-~!}-t!$D\A!%9T,!%7s~!%7sDcQ8CO7S:U!sgZ8D!%3a$:V!$02C!%5cC!$L5Ep!#<j/!$Ii~012_!s+$!%RdE7v!$jp$f:Q8LO2S:WQ!%4+$<O2S:XQ!%4?-@!#47$7!#QI0!s+G!$0LH!%P}>!%Pp-!%4=T6!%4=A!&h'$!#6$~!#6$K:0Q3qQ9QQ9|Q9~p+03\!~p~!~pe!$\G0g037_!s-%8H!sH$aO2Q7GO3!${%6!$z~G8c!$ys1!$z\I4!$z\H!#4pe!#3e9g!#H}AfQ4IQ!#?E6!#6$sj!$ZuG!%d&D!%Bc,!#kmL}!#A9,!$>d{!#5DF7sQ!$yL&Q1Tf7Q1Xf3!#B?'TQ7~f9!s0+!%C$+4!%C$$:YQ1_f6!$X&$:Z!sO+>!#5k$6!u_$!#5eo!#5_?EQ4y!#5_<p!%_;16fL!#5X&!#5S,3O!&ve$!#5N~!#5NH!$470!$49%!+Q}'391S:[!$4;%k!$4;bg!$4;>h!$4;H:\Q5uO2S:]!#e}%]Q9n!y^'!$&e':[Q:\Q5{O2S:^!sO&^!sO>|O2S:!'%~%:_Q3`!sO;}O2S:`!sO&`!sx>~O2S:a!sO&a!#KU$!sO760O2S:b!sO&b!sx=61O2S:!&Y[%:c!~<%2!$5;1O2S:deQ:deg03:5Q:\!$58%3cQ1DO2S:eQ4U!&+r%5uQ9nO4S:fQ29Q!s@0{!s@&g!s@4|Q3`O4S:h!s@4}!sZ&i!s@4~Q4jO4S:j!s@360!sZ&k!s@41Q9}O4S:lQ2=Q:eO1S:m!y-1S:nO2S:oeQ:oQ1OQ3qeQ3qeg03;>!zp&l!zpch!zp?i!zpHQ:mO2S:peQ:pQ9Qg03<GS:q!$B?%k!tx&m!txci!tx?j!|jJrQ4Ug03=OS:sQ27Q6EQ2?O4S:tO4S:uQ1TQ!u0-!sU$Q!sP&F!sP&vO4S:w!sP?CQ6H!$Hv+ZO3S:x!sc&yO4S:z!scA!&MW$6DO3S:{Q4MO4S:|O4S:}!tmA!sP%~O4S;0!sP>:x!sP%;1O4S;!|n%S;3O2S;4O2S;5O2S;6!$6Y$!}U%4}!#:O$8{Q4dO2S;7!$6l5j!$6l%;8O1S;!$5}%Q2fQ;8!s>%:!#E;H;Q:<!&Z6%!$5H@!$3q%;;Q!$3d/c!$3d;;<Q3|Q!$4o%S;!$6$%Q:@!&d<79!$kQ$!sn7>!$5C%!t4%S;?!#Xs+8!sr/8rO2S;@!sc1A!#]2y!$4W,!$#qDQ!$s%+!#\%N:I!vD'^f1!$ia%!#?_3]!$4v/2O3S;!#Lq~!#LqKQ;9Q!zCV!z7/!zO/;;Q;<Q;=Q;>Q;?Q!xF/41Q!%kj$!xFh!$4,I!$yM%!&&A&S;C!xIQP!xI$^f1!$oT$!~G%D!xL96!xL0!v~%!#Co~!#CoI!$E9'^Q6ZQ:r!$qv$;F!zh&!uW%Q;F!uX/GO2eg03>US;HQ:rQ6EO2eQ27p-0Q4X!#61&tO3g03?ZS;I!#6R/P!sG-S;JO4Q!sl%;JO2!$]<,101eQ:ueQ9QQ:wQ;6!%2L%!%QH4j!#6&$K!sD$TQ:H!u'&!sP5k!sP%L!$j&,!%fA$S;!-xo$4!#7g+;KO2S;N!uw'K!sZ2S;O!|'Z!#7H:!|'>!$jf~!$jfE!%N6D!$j9g!%M5C!$j9J!%3F%!%Ln&S;P!$j-~!$j-?!%LO$8nQ!%L;+VQ!%L,~!%L,,?!%L,$;Q!%%e/?!#<o%R!$iw3?!#QW%@O!%L,/]p+01^p+022p+044p+045!$iw~!$iwLS;S!#:@~!#:@G!#fNA!%=>18|!%[a7;T!#l2M!}gE!#]0D!#kkD!#kLD!$%3E7VQ7Y!$%'$!%zi+;!#m7[GQ7oO7S;V!#=uID!#=u1W!#lT~!#lTN8J!%7>'S;XQ8IQ:WQ:XQ7}Q8OQ1UQ9G!'-i0!#3+f!#l=>!#3'%>Q3EQ!~y2!#]\0!#3'8!#3%&1b!#3-'3!#3-$!%yO-!#3-~!#3-AYO4!#=]&VO2S;ZQ9=Q;KO1S;[!+I2$!#A=168O2S;\!sU&]!#A@+\!#>{5^e!#@R%6F!#A@6vO3Q!#A;:vO3S;_!#A;+_!#A;5w!#A;$zQ;5!#@-+!%,'-j!%,'/S;`!$|B,;aO2S;b!u5'`!&bX$!#@Q$c!#@Q~!#@Q~!#@QS!%'d~!%'dv!#Q$%!%'V&S;d!#@Q~!#@Q?!%'O'!%'E+VQ!%'0~2_!#4?+!#4<3!#42$!%'01@!#@7~!#@7he!#@7~!#@7f!#?i~!#?i7!$+u<!#??H!&=Q3O7S;f!#@e~1DQ!&\N$!#@Z,g!suC!#@;J!%70'!#Ag&!#@F,h!#@F~!#@FN!#@:$1Tf:!#XH%3Q!&X^,S;iQ:XQ1UQ:Y!&;E$;j!#@^%!%7P%!#9q&!#@f~!#@fZ!#3Z6!#@f=S;k!w>$!#Zb~!#ZbZ6HO2S;l!#>D-m!#@P+l!wN,O2S;n!#@K&:x!#@K6y!#@K=yO3S;o!#@K+o!#@K5z!#@K$}Q;!#YS$!$|y'|O2Q;7!#u+%U!#l,%2S;pQ!+%l%3@^S;!#kV+1QQ4|O1S;r!&=7$4MO3S;sO2!#6X~!#6XDQ1!$v[p:!%_K/!$jXU!&Hy%!$PK04{O2S;tO3S;u!#3]'vQ;C!#iDD!~Y$TQ:HQ:O!wt+!#iF&!s~%wO2S;xQ;D!#iQ0f0!#cz+!%VE$!#iE~!#iEF9QQ;pQ;s!#Fv~!#FvD!yF44!&9]0!xNA;tQ7UQ9!%T{&!x';Q;p!&8y~!&8yLg03A^S;y!~#+!'>Z$!#K@~!#K@FQ!#s8b;v!#rfR;x!#:x3]Q!#rG~!#rG~!#rG~!#rGs!#5d$;uQ4JO3S;z!#B>/!#rRWQ;wQ1d!#@]2!xE-!#r@~!#r@KQ3\g03BmS;{!%x_&!+7@%!%SK,dO2S;|!'[]+;{Q2fQ1Ug03CGS;}!s`+!sX'50!+7D-!#6I~!#6I~!%XR'!+4_D;|!'[\~!'[\NQ1!+4C&4|!+4<-1^Q4|Q6vO2S;~O2!%QX$4f1g03CiS<0!s[-YQ1;f1O2S<!s'$!sh$<1Q;~O2S<!'wD%!s<+!s~%1d!$8U%<4Q70Q<2Q<3!sJ4!&lI,dO1S<5O2S<6O2Q72Q<2O1!&lw@<1Q<!&lk&!tg%7Q;~Q<6!'@m9^!'@mE^!sS&!'@m5^!'@m8S<8!vB$|!'d/&|O2Q6vQ<5Q79OBO<O6f0O4Q<!'QJ6!/|n$2S<9O1S<!#M8$VQ2fQ<9!s>%;!|4H!%d>$!$0~$!'N%%<<Q!'Mt/cp!'Mt'!$061<=!$1xA!$0q$S<!,ou$V!s9$!%@B4;!t&8?Q3|Q8r!sh&@Q;@!$1z5!0'%$S<A!si8B!$1}%!t/%S<C!tU,;!$1}/1!s`3!$a;B!xJ%!~m3!%phE!#H1U;uQ!&+AMVQ4IQ;zO!$O~4!tIV!%-F%!%hE'<E!tLG90!tL+!#V?H!|u'!#Ic$^f0!#I`$<F!%4d$X!%ro$<F!~y+!sQ%!&`$$Q1Xf2Q98!$4Y7Wf0!#42%HO2S<Gp,1SfF!$f%~!$f%Li2t3Hx!#89$tO!+CW/O8!$L62Q!$/>$!v6%HO2Q;G!u}%!#Qx&Q!#Qs0<HO1g03DPS<IQ2`Q6!#NT$O1!#R&%O2O2e!#Sq1:{O4!#TA4|!#TA=|O3S<!$/{+<!$/{6}eQ9QQ;0Q;3!$/{%!$/c';M!uV-!#V<'<K!uH3lQ1Qf0O1Q!uB%!%gN+O2O1S<L!uJ-!v^$!#UR&;NQ;!#PT%!s{5!vE$;KO!,Yu'!#U<&<M!#U<~!#U<F!#~#NK!&<P:!#~8'S<N!#~;+O3S<O!#eRo!&X6E!#~_~!#~_'!#~#EW!#dmM!#6,9;PQ;W!&642!#dU~!#dUHmQ!'>B03Q:Z!'>80tf=O2S<PQ!&5k-AO2S<!#^e,!&5^&9<!'=s~!'=sB!#~]a!#qQ+!#dw2!#q[%!#8$$!#[d~!#[dI<KQ<M!#LA~!#LA~Q!#a4'5N!#LAB<K!&m_~!&m_M!#[_,;K!#Py';SQ;YQ3\Q!#Qo,!&KX'!#Qt/!#:C+R!#Qy4Q!#Qt8!s95!#Q~~!#Q~~!#Q~-!xcFR!#Q~~!#Q~NS<S!#R%+;L!#R%1;LQ2f!'{7,<T!#E;$p+030f1Q!#R-'!$Hq4l!xz%U!#PS%V!#QZ+<UQ<TO2S<WO2S<X!#?k%!sG1!yd+!#RL$YQ70Q<VQ<X!sO4!#Pu,!sZ&1S<ZO2S<[!#RQ%V!#RQH<7Q<WQ<[!#RF_<8!uU$!+D[&<UO2Q<TQ<ZQ!'kbM78!|#8S<\!#RX-YQ<:Q!#R%O<<Q!#QM=<>Q<?Q<@Q<BQ<CQ<D!$2R\!uY&9Q4=Q<N!#B_3!&XZ$!we$J!&Wy5S<]!$z^7!'AS,!$z:&8!sG0!'/i$8O2f8!$zA,!s2-!${+0Qf3!${778Q7R!s^$!${8'!si2O4S<^!#R,C!#DA9}!#BiC!'foV2Q11Q4r!#XG$!#d}'O8S<_!t>D!#u1V!#u'&91O3S<`!#T4S!sg%<`!&FL/!'C5~!'C5$1Q1k!v@-!$}TH!tCb37!t>-!'dSh91!$,s+!'dP&!s}a!$:D$1!srJ!$IM:}Q7o!#YMD!#XxH!yy+7h!y8-!#Ju+S<a!#J|hi2u4__x!sX%u!s+$!&ZBODQ97Q3zQ1W!#^f0b!#ZS+1f5O2S<c!#Z2+1^Q<c!#;+0!#KQ%:!s0+<!#B?%^f8!$+W$!%%S$W!#Kg%@!#[2'7f8!s~%8!&Z1%_f9Q1a!s}%!#KoBS<d!#Kl]u!#Kr4!$W]'B!&ZA4!+SS%<e!#L$1]p+04C!#L$$B!%9,,<G!#L'-Fp!-wj%25p+046p+0!$nJ%OBS<!,0@$!#B/~!#B/E!s+$!#]H8;ZQ!$Ki&;^!#Yn>]O1Q!#ZW/!#\{26F!#\{6~!#\{=~O3S<g!#\{+g!#\{4;0!#\{$2!%;+%1TQ;bQ;c!y|'!#I_+ZO2S<h!u29a!#[z5i!#[z~!#[zh!#[>q!$KkD!#[>D!$A8f!$@cD!$LWD!#[>EdQ;h!#[>~!#[>W9E!#[>14!#[>/<PQ1UQ7{Q99O2Q7~Q!#[2/!#6y'Q9;!$<S-!#[4O!#[:~!#[:9!$Me@!#[:~!#[:ghQ<i!#UU~!#UU~!#UU+7Y!#UUCh!#[:~!#[:Ya!#[:+!$RB~!$RB~!$RB|!#74~!#74+!$PqP9D!&zi+!$5Y+!#7#~!#7#O8IQ!$PU$!$PJ-9G!$eL1!#6D~!#6D+Q!$OJ~!$OJLQ!#_S-!$fv-kO!&l{9<j!#_x1<jQ!#_k>!sx+l!sx<k!#_x%l!#_-,k!#_x%mO2S<n!#_x%!sG1!#_x1oQ70Q<lQ<n!sO3!#_c$p!#_c%l!#_cLmQ<p!#_cckQ<k!#_c&k!#_c'!#^x0o!#^x~!#^xf!#^?,!#\WD!#[$~!#Vm'!&yp'S<q!#[3Zq!#[39!#Twj!s+$!#ToW!#TZ,Q1^f5!&{b0S<r!#Tg0r!#Tg1!#SHrQ!#R&~!#R&g1TQ;nQ1TQ!#On:m!$,h+Z!vL-!$01?x!#R45;1!#R4<;1O3S<s!#R4+s!#R452e!%Wj1g03E0!sv/!%R`$!sy$O2S<tQ:tQ29Q<tQ:v!s/'y!s/'|!s/'~!s/&;1Q2=Q<t!&_q1<uO4S<veQ<vg03F9p,2fxQ1ig03GES<w!+r/%61O1S<xO1S<!t1$!'k,%!s/Y=Q27!%O$2S<zQ29Q1>Q9hO1Q87Q9hQ62!$/<$!s<24!#kM$!s<&!#kR&{Q9jQ:nQ<up+03nQ!%Q9[jQ!%Q9=k!%Q9:S<|Q5X!%Q:$Q21!,=c%lQ23g03HOQ6NQ29Q9hQ5^!#z;%!s4$!s=+9c!sF,3X!sF+5^Q3Y!s40Z!s40[!s40^!s4,v!s~'d!t8'L!s8'f!s8'I!s/'4!s/'K!s/'?!s|,5e!t2/5f!s4+9e!s=-h!sK0i!s40j!s40k!s40l!s40m!s40n!s40o!s40p!s40q!s40r!s40s!s40tO!x/$!yP$3!s$aQ29g03IXS<}g03J^S<~!%Uj-!#Kl&!&i}$9Q<}Q<~!+|#+!+wn$5xQ1!-rG$!sJ-!+x[$!sf&g03KdQ9f!$A/$!sp=6>!sE%=Q<}!uR,S=0Q<xQ!%],$!%^`'!%^O'!%^>'!%^,'!%]t'!%]c':lQ!%]l12R!u[$2Q9mO1O1S=1!tf%!sJ0!ut&!sB8V!s=83X!s=9Y!s=9Z!s=9[!s=9^!s=9_!s=85P!s=9!sT:`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=%!%e|2!s$c!t6$sQ6E!s/'F!s/&:x!s/'{!sA7=Q:s!~+'S=2!ss,!#>I$:sO2S=3Q!%a-$!t/%6FO!~e$=3O1O3Q=!$DG$R!s%&9hQ1DO2S=4Q3cO2S=5Q9hO2S=6Q4UQ!s4$!s/$4Q3cQ4U!sV%!,-@$O4!$u^$64!vV%!sYD4{!sY+!#4I%=!1L_&9S=7Q9OQ3eQ4Rg03LlS=8Q4>!''\$2S=9!sy$!s9+Q!sU$O4S=:O2Q1IQ=9g03N5Q1iQ<wQ<yQ4MQ<zQ<{g03O6Q21!#>M%!$Y%$<|O2Q<uO5Q!'+g&8Q=:O3dQ4Ng03PBS=;Q16f0O1Q16f1O1Q1!&}3$6f2O1f1f0!+6['4Yf3!,{a$Y!1NU$O3S=!+q[%!sI,!&_T$!s/$0O!1[B&6f3O1f!-/5%1000S==Q=!'2f$6f4O1!t$$!+#9'3P`!,vi%3f0n20!#Db&12!s-%0i2v2b!#Fv$vi2w2b!'Bq$w!s+$VQ!uJ4==pB112v!s+$w!s+$Vf0Q1;Q2!,a\$1O1S=>!+LA&1!w1%!uG$!sK%!uI$Q1;Q=>O2O3dO4i2x1!#Hb$xf4f3!t~&!/5_-Tg03QDS=?!%m:%o!%m:bkQ!#C#=lO!%m:G=@g03RIQ=7O1S=A!xM%TQ26!#JE%!1V5$3SMg03TUQ9jg03U]O2Q=AO2O2Q2?O3S=B!''F%1J!x^%S=C!'0c$41!,Y64!v$%V`S=D!#IM%mQ=@Q=7O4!,[T4o!#Do%!0xP10!'+V%!u5$Wd!u5&EO2O1g03XfS=FQ=@!s_$g03Ym!sG&GO3!,\-%!#|X&!,Z[$!wl/Q!wg'40!wgcl!wg?m!wgJHQ!w]0!w2+!w%+2!w%8Q!v|+nQ=H!v|94!-e<%3n!v|:HQ!vr%Q=FQ=H!ss&!vc9!,`lH4!/fh%4!,`V$S=I!,`o0!/fk^4!/fk'3o!w#$!{m%!,`o@44!zn%JO!,`rI!y912!y9cn!y9?o!y9JK!y9=!uO3!y0/40Q=K!y0/!wT-!xq+K!xq/K!s\&!xq3!v203!v2co!v2>40!v2JLQ=Af1!v25!xg+5!|EA41Q=L!|E:3!{'&1!,hq1!vR'L!vR/L!ss&!vR1!|=J!/kF%4!/kF$S=M!|=1!/kI^4!/kI'!#yS$1!v|%!|=B8!|=%N!|=J!y'+5!y'b41!y'?2!y'HQ=Af3!y$51Jf6f1O2Q!uL3!x}04!u?&6!u?c2!u??3!{DJO!}m0!y+,4!zA'O!zA/O!u7%!zA4!u~47!#dw$!xX$9!|-B5!v/&7!v/c3!v/?4!v/JP!}a:7!|O&5!}a15!vF'P!vF/P!sP%!vF0!}_J:!t6&8!}_&Q!}_043!}__9!}_+7!to$!v6%!}_B<!x,5!}\<!xt29!xt-;!xtB8!xt&:!xtc6!xt?7!xtJR!{}0!wJ,8!x]'R!x]/R!u7%!x]2!uS-9!uS&;!uSc7!uS?8!uSJS!{I:;!z9&9!{I19!uj'S!uj/S!sP%!uj-!{GJ!/mJ%4!/mJ$S=T!{G1!/mM^4!/mM'4;!tm$!v4%!{GB!/mMN!x@+;!x@&=!x@c9!x@?:!#:,I!zj-!vm,<Q!'UH,4>!twc:!tw?;!z9JU!yY/U!xu%!yY0!yD3?!yD&=!yD&V!uU+=Q1Q!#SB%!x6%?Q9K!x#$1g03[0S=WQ!s%'!sh%;rg03\2S=XQ3_!$%g'4<!$hR-!#VX$QQ!&+k64<!$&0$V!u8%X!$_R+gp!%0@,O3Q;rQ!t37Z!t-3!sB,!$'86!t30!w+%2!vI+S=Y!$%8+!xi%!v:2!xi+?!xic;!xi?<!xiJZQ6N!xi+Z!wX%=0!xi>!-vp%4!-vp$S=[!uU+>!xi3@!xi+S=\Q!xg2>!wU6=!xb3S=]!xe<=!#_#$!+$J$S=_!xk1<AO2S=`!xd8=!xd+S=a!xg5=!xg<S=b!xj2<O2S=c!vM+!#4\$ef0O1Q=Y!0/N%=!,T|$!vg3A!vg&?!vg&d!vg+?!vg3A!vg$S=e!tS%f!vj3?!u[6>!vj5g!%,2&!vF-8!vc$h!vF8>!vF-i!vF5>!vF>j!vF2=O2S=k!vF-0124f0Q=^Q9=Q=!/Z&%!|?%!yh/!yN0!xz$=^O1Q!xG+aO3Q=bQ!wI-!w;$<Q=fQ1<!w;5!/~j%4!/~j$S=l!t:+@f0!vu3@!v26?!#4E9!z[2?!#303!#4=%>!#4=>?!#4==?!#4=J>!x[%m!w1/df0Q=eg03\oQ=e!w3/!z4/=e!ux-g!uO9>!tB'!yI'iO3Q=jQ!xK-!wH&!zy%B!zy$!wR8C!wR&A!#@g0A!wO5A!vJ6@!wOI@!wO5;R!wE:@!wE>@!wEK?!#8\,!wB'p!#A1&6!w?,!z8-!sE$Q!wx,!#:T$!#BBPB!vF$!tx%<g03^5S=n!-<;]!wg$!t#,!v#,A!w>/S=oQ4|f0!%HC44A!%HC%=!wR$!%H@&=!v]%!$=@F!%G=$E!&Q0%!%Ec&E!%G:4G!%FO5!sd&!sA%S=q!sg,G!sg5I!%G86=r!%I#A!-c&14!-c&44!-c&7!,rU'N!tk&s!so-Q=s!&T/7!-rt%=t!sx7!#PF$!-t$14OO2S=u!'bI2!-d>$S=vO2S=w!sm0!%I=C!%[M=!$>t?;uQ6sQ!%iV'!%iLEIQ1DQ<FQ<FO3pB!%i%+!,BXHS=x!s/$!%&G~C!}WSC!#4z%B!#4#+=oO2O3g03_IS=yp!|v$!s:$<g03`eS=z!}wbD!tB&C!#5C5B!}~1{!#9+$|Q!tW%BQ={O2S=}!#6Q5B!sX%~!so/!yr$!%Ph$S>0p+04@!~t8!-_@$2S>1O1S>!'Y]'fQ>!s>&3!~zN!,{T$S>4!{[,F!};5H!~<7>5!sj&!sD%S>6!sj,H!sj5J!sj87!#3$A!~?&>8!t&,N!t&5P!t&89!#3-+!~7%S>!+n^%>!'p@%Q>:!#311=v!sq8<!#3#%!#3J%>!'o|,PO2S>>!#3&2!/#=%>?!sp3@!%UAb!#3,?8QQ6s!&OD+!%RlN!,&y$^f0f!y[$AQ>A!#3?&!s+$!,3F+X!#=^/!sx$!$VC~!$VCF>2Q!{]J>4Q>5Q>6Q!z9>>8Q>9Q>;Q><Q>=Q!wze!$Q;9!$P6@!,f+$!%`m$V!+^^$>!&0j'>C!$o,N!%}#;!tP@!'%P$!tB+!$_0$!yiO!%YT%1ZO2Q1_f1!$|o%S>!+MP$TQ8J!$PP%_f3!'$;$>EO!$mj4!zA0!'5V1X!#Da$Kp+04LO!+Su$!$P3~!$P3F+044OG!#:|RDQ=WQ=|Q1QQ=~!#H=0>0!#;+%b4S>FQ=}g03cTS>G!1%w$[9S>HQ=}!#9U-g03dfS>Ip!#I7%4O2O<Q!#FNcE!#Jp+D!#;X5C!#;X/>J!#Js<C!#Js4<eO2O3S>KQ>F!#<2%CQ>JO2S>LQ!ub$Q>HQ>L!sj/Q!uX%A!uX%S>M!tZ2ZO2S>N!#H/:C!#<9&O!#H/->O!#H/K=qQ=r!#:I%!/<b14!/<b44!/<b7!#;G@!#Ei%!#E\/!sr$!/:a:!#F^%!sR&=t!#;#1>?!tR87!sy,!u8,Q!sb0gp+04!/&t$S>P!sg2!#D]~!#D]Z!zj$>K!ze,>N!zN$=yQ>M!s3%<Q!#DOcF!#Sm/E!{{6D!{{1Q!{{=DO!#XA9C!w{&!#Sz7D!{O+R!|O%S!uY$!|R'DQ>QO2S>T!|R-T!tA/!|R&B!|R%Q>RO2S>!$jY/!sL$!#Ti6S>VQ>Qp!#RG&A!|t8D!|t'WO1S>X!|w-W!s>%Y!#=PH6Q>7!{|&!#D{$S>Z!zk,J!|}5L!#CR7[!}$B!#Cj&\Q!#C]/!sx$R!sx8]!}-$!#Dh$S>^Q=w!}%1!#Eu8_!}+&!#DY&`!uB,R!}/5T!sj8a!#D|~Q9DQ6s!&c4,!%>}&5NO3S>bO3!#E=\Q>!+^s-!&~=$^!,NU+!{R%!#>91!|;2Z!#ET~!#ETPXQ!{&P>ZQ!zD>>\Q>]Q>^Q>_Q>`Q!xRe!#DO9!#Dqf!%G$E>b!$o}G>b!#EC`!#E&'!|C&^f!#4U/!'=\%>cQ!#E8SZ!#E8$Mp+04N!#E8~!#E8P5!#E8TFQ=WQ>SQ1QQ>V!#eL3!'pQ$>FQ>U!#8x,UO1Q>Q!#BE0O<g03f6S>d!$%MF!0gd%4!0gd54!0gd^4!0gd'4!#>,$p+04!0gdB4!0gdIfFQ>d!uK>!1oB%4!1oB1!#gn$!uK_!1oB'4!xT$D!w`%!uK&!3$&:GO!ud11JfI!$3h,!1oaA!#mA2F!#?J5E!#@R0e!#@R<E!#@R:D!#@R>E!#@R'fO!#mQ5E!#mQJD!#A8$gQ9Q!w{5!/i+%4!/i+1!w/$AQ>g!w|]G!sd$!w}$!zE$!#le$O3S>hO<S>i!x'?FO5S>j!zl1B!x$&!/iP5S>kO2S>lO2f5Q9QQ>iQ>lg03fP!u$U>F!#DX/EQ>eO2S>m!~^-m!xG/!~e&C!#DX&fO2S>n!sT-nO1Q>e!#E#0S>oQ>hf0Q3eQ1C!tB,!t5-!xp+!t77S>p!t:&!sV'p!t26qO!$\/$CQ>oQ>qO3e!s5-hO3eO?!vL$jQ>kg03g^!wS8p!}8$FQ2>p+04?f>Q4NO:!wb%f@f1g03hmf1Q2>Q2>Q4Nf0O5O2i2y2Hr!|[$!-Y@$0!$|J+i2z4HDI!%@&$zi2{4HDI!#kI${!s:%!s2/i2|3Hm!,+L$|!s+/i2}4__rc!s4$}!t3$|i2~4Hinv!s4$~!&=K$n211100001012!s/$0!$/r$xi303Hf!tt$30!sSE12HR!sR$1!sRC!#6/%!sL&0!sL-123000i321epB2132i334Hsok!s4$3i343Hfb!s3$4i353Hv!s3%5i365Hpin!v#$36i374Hsc!vT$37i384Hsc!vp$38i393A!/^k$39i3:3C!/_d$3:i3;3C4!sM%;i3<4Wlb!sw%<i3=3P18!uV$=i3>2P9!s2$>!u<+0!v6;?2P2!sR$?!uh7!sR1@2P!t2%@!sR?2!sR$A2UO!tk$Ai3B4UPB!ud%Bi3C4UST8!s4$Ci3D3US!s3%Di3E3FRI!s3$Ei3F3Pzf!s3$Fi3G3Pza!s3$Gi3H3Pin!s3$Hi3I5Pstrm!s5$Ii3J2PS!s2$Ji3K3MO!s?%Ki3L1T!s1$Li3M3MZ!s>%M!s9'N3_H!vR%Ni3O3HG!yC%Oi3P3_H!ul%P!v@EQ3_H7!sS$Q!sSER3_H6!sS$R!sSES3_H5!sS$S!sSC!xcET3_H4!ss$T!sSEU3_H3!sS$U!sSEV3_H!yf%V!sSEW3_H1!sS$W!uwEX3_H!s3$3X!sSEY2_H!sR$Y!zhEZ3Hfl!xv$Zi3[3HIN!s`$[i3\4HOUT!s4$\!uDE]5H!zG%013]!tqE^3HPB!sS$^!sSE_3HHD!sS$_!sSE`3HPV!sS$`!sSEa2HW!sR$a!sREb2HS!sR$b!sREc3Hsp!sS$c!sS=i3d2RF!wB$di3e2Ch!s2$ei3f2Cp!s2$fi3g2Cw!s2$gi3h3Hol!s}$hi3i3Hao!s3$i!weEj4Eout!sT$j!sTEk3Ein!sS$k!ubEl2Lh!sR$l!sREm2L!v5%m!sREn2Lw!sR$n!{+Eo2HC!sR$!v/%Ui3p2MF!s2$p!t8C!sL$V!sLH!}_Fq3HR!tY%q!sSC!wNC!sl$X!sLHY!xBEr2Zs!sR$r!sxHe!v/Hf!sLHg!x/C!v{%i3s2MP!s2$s!w/Et2M!}E%t!tRH!#65Eu3Hpb!sS$u!syHY!syEv3Ha!#C'$v!sSEw3Hsc!sS$w!sS'1!{X<x4El!-PR$3xi3y3Eh!s3%y!xxEz3Ew!sS%z!sS=i3{3HS!#;@${i3|3HRZ!s3$|!t/E}2H!#8&$}!u>+0!u>;~3Hc!#;y$~i403Hc1pB0140i413H!-^,$41i423Hp!t-$42i432H!wn$43i444Hret!s4$4i452P!sf%5i463P1!s3%6i473P1!sf%7i483HRG!s3$8i493HDI!s3$9i4:3ra'!s3$:i4;2!th%4;i4<2!tg&<!u[$di4=1X!s7$=!s7$Ui4>2m!sI%>i4?4reg!w&$4?o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma init_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  ds_wrap X = 1 -> ds_w_bits X = 15 -> ds_strategy X = 0 -> ds_level X = 6 -> ds_strstart X = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_putShortMSB) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 30876 /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x204)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hwr Hwb Hstr Hlv Hss. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_wrap C48. rewrite Hwr in C48. sc_cell Hsc ds6u_w_bits C84. rewrite Hwb in C84.
  sc_cell Hsc ds6u_strategy C200. rewrite Hstr in C200. sc_cell Hsc ds6u_level C196. rewrite Hlv in C196.
  sc_cell Hsc ds6u_strstart C172. rewrite Hss in C172.
  run 60%nat [false; false; true; true; true]
    [RVal (ELit 1); RVal (ELit 15); RVal (ELit 0); RVal (ELit 6); RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hdr2_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> ds_strstart X = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x204)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_adler32) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw 0 /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x23c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hss. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_strstart C172. rewrite Hss in C172.
  run 12%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma call_adl : forall regs m1 m X (ra' : word),
  DI m1 m X -> HREGS regs -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 1 = ra' -> ret_ok ra' ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M X
    /\ HREGS R /\ getr R 10 = zw 1
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs M a w v)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI HRG P11 P12 P1 Hret. pose proof HRG as (P8 & P2 & P9 & P18).
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  destruct (ADLN m regs SP ra' ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; intros x Hx; apply MF; lia) Hret P1 P2 P11 P12)
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch m1 m M X _ HDI Hag); [| exact HGR']; unfold ADLER_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split; [exact A10|]. split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2. apply (cell_agree_out s6u_segs _ m M a w v Hag); [| lia | lia | exact Hc].
  unfold ADLER_FR6U. intros x Hx Hin. cbn in Hin. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma hdr_st_eq : forall X, ds_pending X = 0 ->
  set_status (set_strm (psm_st X 120 30876) (cset_adler (ds_strm (psm_st X 120 30876)) 1)) 113 = hdr_st X.
Proof.
  intros X Hp. unfold hdr_st, psm_st. cbv zeta. dsred. rewrite Hp. destruct X. reflexivity.
Qed.

Lemma adl_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw 1 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x23c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_strm X (cset_adler (ds_strm X) 1)) 113)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0x250)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  apartF 1%nat 6%nat A16.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 1)] 12%nat
    NoDirs NoReads NoBounds (@nil Z).
  clear_aparts.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KAdler; KStatus].
  ex2. split; [exact Hms|]. split; [the_DI|].
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpret2_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_pending X < 2 ^ 63 -> ds_status X = 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x250)) : word) m s6u_rom) (mkst R (pend_pc X ((waddr! (AddrU.f_deflate + 0xf1c)) : word) ((waddr! (AddrU.f_deflate + 0x260)) : word)) m s6u_rom)
    /\ HREGS R /\ (ds_pending X = 0 -> getr R 10 = zw strm /\ getr R 13 = zw 113)
    /\ (forall r : reg, reg_in r [10; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hpd Hst. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_status C8. rewrite Hst in C8.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    run 8%nat [false] [RVal (ELit 0); RVal (ELit 113)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; split; reg1 HR Hfr | fr_weak Hfr].
  - run 8%nat [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma g_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xe2c)) : word) m s6u_rom)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 113)] 16%nat
    [true; true; false; false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
