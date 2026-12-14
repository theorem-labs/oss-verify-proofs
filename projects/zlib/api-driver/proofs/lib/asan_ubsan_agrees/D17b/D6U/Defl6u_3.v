                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): its slow runs over a text-local symex_open (E1/SymEx2Tac.symex word for word, its `run` written E1.SymEx2.run, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_3 () := KReplay.lz_vm "#$$bI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C9!t4Z2E16MemRel7frangesC!u#[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR6u!vcf9!s7$_outI!z@=Z!wvh:in_!wy&!zD25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3sub!s_>t!|l>Z02C!t\8not!tu82eq!}e/!|U:2!vO_7BitsLib2BR!yOe6Segs6u8s6u_segs!#3,F1!|bpFd!x#=mulC!#3ww>ds_lit_bufsize!uGpRZ!u&y9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_!y?`!t-@<ds_hash!t1%!~yf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!vml9TreeM!s0$tree_len!t{i9dsl_pendA!#;&e6mapped!tgh8dsl_SIZE!sth=p!u[$ing_buf!uaf5cells!#;O;3nat!#Ej-!sE71!y4l6ZIface7arr_get!#9I|!vb/!u3wlen!ySip!#9@&!stg6p!#9-$!srjhea!|1aZ!#4h&z!#4hq6p!#9[$!tkg9zsl_input!#?cd!zF$BlkApi6u:zsl_outA!#JvkKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!~&s3arr!#43x8cs!yk&!#Gz;ad!#H?<6of_natC!#L-;length!u2y:cs_out_!#EY{<cs_avai!|,$!#O[?!#LPo<region_facts!w^=p!#74a!#3_&6zp!#D&c!sr'5zp_i!#9i\3D6S@DeflSlow6_1_free6wf_lbsC!#^4?;bv_unsigne!zl44Znat5Nat2Z9is_nonneg!vv<>pow_po!sN'!#Tc74True!#V[=:pow!sf&K!#UK:1!#^z;:comparison!t2>7!sL%e!#AJ;4list01I4!sg&9micromega:ZM!s1';!s|%!wk$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!vaA!smJ5!t_E3!x:<8B!v<&!sH6!{g-CZ!sT$Checker_sou!xo?bool!#`==!sF%1!t@A=!t@0!sR6!{_&4find!#9Nn8apart_ij!tB6;ZifyClasses;rew_iff_rev!#cS2Peano2lt!siB5mkrelI!#Nm?0!#7N=6inj_l!#:2_:FillWinMem5!uo$!uA,5Lists7ListDef3nth!x`=prod!#h~]!#:p'!#EG%_free:zr_!#=z$!#RO<!tG%1!#9573and01!#KhgA!#ZK,!sE%!#9FA!#3'6!#9F:2!~ED5Psatz06!sOK!tLO!#7-F6!sJF3!#k~8or!#;v3!s@%5Fals!#tBh<disj!#oL&!#5cD7!#M3iSlow6u_8B!#_[$!sJ%_out6u!vNF7!#og76eq_ind!v3f?cell!tc-!v6E5!tDg!t>+_tra!#ac`!sy&@!sy,weaken!#8;n5in_F!#95pRZ!sC%!#U|oin_GDo".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
  ltac2:(KReplay.run1z (kr_t_Defl6u_3 ()) [] "#+7bp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]g004Cg005NS1=p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006]S1>g0082S1?f4f3f1O<g009HS1@f1f4f3O3g00:US1Ag00;3S1Bf3f0O2g00<AS1Cg00<\S1Dg00=8S1E!t%$Q1>O2S1Ff1!sO$=US1Gf1Q!sD&g00>1S1HQ!ub%IO2S1JO2O2S1K!uO%i201xpB1120Q!u}$>OS1Lg00>hS1MQ1;f7f0O1g00?BS1NQ!v4%OO3O1Q1LQ!sI'1O1Q!s<%!s}%!sx%f3Q!v>HQ1>Q1?f8f7f5O<Q!ua$?dS1Pg00@kS1QQ1H!xF2B=S1RQ!x`4Q!s;,R!s+'!xm&SO1S1TO1S1UO1!s$,S1VO1S1W!s:/O1S1X!tB2!sq$RQ!sO5Y!sO7!s+%V!sR1O1S1Zg00Bb!u~=O6S1[!vK1g00D1S1\g00DNS1]!sV$O1!tE$!{:$^O2S1_f8f6O;!v[%F3S1`!w?M9f8g00GBS1af6!x[$HbS1b!s2&J@S1c!s2&K^S1df6O1O?Q1C!xm$Ag00M<S1ef6O1Q1e!tm&O3!sG/N\S1f!sG%f!sG-MQ1AQ1]!s?%!uO'O3O2O2O2!yRP:f8f7O<f0Q1PQ1QQ1XQ1YQ1ZQ!vl3Q1_f:f8!vH$Q!vCO<f;Q1af9O1Q1b!s,%c!s,%df9!v/0Q1e!s?%!v&6Q1f!sB%!u}79!u}9!tvQ=f<Q1af:!tv%!s,$c!s,%df:!tv4:!tv>:!tv;:!tv5!wsP>f<f;!ws%!uON?f>Q1af<!uO%!s,$c!s,%df<!uO4=!uO>=!uO;=!uO7!s{->!s{>>!s{;>!s{3!vJPBf@f?!vJ%!tT'@!tT>A!tT;A!tT5!s]-B!s];B!s]1!u1PFfDfC!u1/ffD!t6;E!t61g00P?!}~DHfFf=!#9#&QJS1g!sY/fH!sR'fFO8!sK%R[S1hQ1Q!sB%fFO4!s>%SkS1ifFO1!s5%UHS1j!sM'p!sM&Q1@!tT+fH!w>$g00VWS1k!su%g00WaS1l!wY&kfHg00XoS1mp,1pO1Q1_O3Q19!#<#'!sr&0O!#<'&S1n!#<D+J!#<D9!~u%!s$'!t9$!un1I!un+G!un$Q!ui%!s=$fG!uB&ifG!ud$Q!u_%I!sV&!u_4I!uD+!sf$Q!uU-IQ!uP5!u6-K!u6F!yfPKfIfH!yf%!ug1K!ug+I!ug/L!ug$J!ug+J!ug/L!sV$J!ug5L!uV+L!ug3L!ugAN!ugH!tl'M!tl$K!tl+K!tl/M!tl$K!tl5M!t[+M!tl3M!tlAO!tlD!wSPOfMfL!wS%!uE$O!uE$M!uE+N!uE/P!uE$N!uE5P!u4+P!uE3P!uEAR!uEF!tW$O!tW/Q!tW$O!tW5Q!tF+Q!tW3Q!tWAS!tWB!vtPSfQfP!vt%ifQ!u0/T!u0$R!u05T!tw+T!u03T!u0AV!u0D!tK'U!tK$S!tK5U!t:+U!tK3U!tKAW!tK@!vSPWfUfT!vS%!t|$W!t|$U!t|5X!tk+X!t|3X!t|AZ!t|B!t61Y!s}+Y!t63Y!t6A[!t6>!v2P[fYfX!v2%!tg-[!tV+\!tg3\!tgA^!tg@!sh$]!sy3]!syA_!sy<!u`P_f]f\!u`%kf_!tR3`!tRAb!tR>!sf$a!sfAc!sf:!u8Pcfaf`!u8'c!t?Af!#Sq:Z!#LgFefc!#Lg%!#</0f!sK'fd!#</-!s=$fd!#7z'dO!#AV%ZBS1o!sH$!t|-HQ13O1g00[KS1pg00[jS1q!u>$g00\IS1r!#Os$]aS1sfdO1O2O7!t%$M!s?%_FS1tQ1AQ!sE'!uy&!|l1f!xK+f!x\3f!v[Ah!#B0I!x&Nhfffe!#?z6h!vq+f!vq/i!vq$g!vq+g!vq$Q!vl%i!vl4Q1pQ!vb&Q!v]$Q1sfg!vX2Q!vS+g!vS<i!vB+i!vS3i!vSAk!#E]L!uX$j!uX$h!uX+h!uX/j!uXIh!uX<h!uX<j!uG+j!uX3j!uXAl!#F#rlfjfi!#AR,l!v1$j!v1+k!v1/m!v1Ik!v1<k!v1<m!ux+m!v13m!v1Ao!#FIJifl!uC/n!uCIl!uC<l!uC<n!u2+n!uC3n!uCAp!#Fxppfnfm!#C&&n!ut/q!utIo!ut<o!ut<q!uc+q!ut3q!utAs!#GOH!u7$r!u7Ip!u7<p!u7<r!t~+r!u73r!u7At!#H/ntfrfq!x'%!uh$t!uhIr!uh<s!uh<u!uW+u!uh3u!uhAw!#HgF!tU1t!tU<v!tD+v!tU3v!tUAx!#Hqlxfvfu!#[Q-!u-'v!u-<y!tu+y!u-3y!u-A{!u-@fk!#bTO{fzQ1afxO1Q1b!s,%c!s,%dfx!#bT'!yb${g00`^S1u!yg;!uk%afy!uk%r!s5/!ys&!so+alS1v!so-2!#o/'w!sw$!sz%O1S1x!t#'b!t#1b!t#9c8S1y!t#'wQ!se,c!se1c!se-g00dDS1z!sj'eUS1{!sj%!vT&1SQ1d!sX$6!sV%faS1|!sV$!sH$!sD'4!sD%h0S1}!sA23!sA%iJS1~!wfM|f{!sg'<g00j]S20!sK$!vx&!u~&!uF&!sQ'5O!#:g/!{0N}f{fz!#3G,}Q!x^E{!x^1{!w]3~Q!xY,!wX/bf|!x?1|!s`6!x::!s`0c!s`0z!s`&!x07|!x0&Q!x'%~!wh+|!x'&Q1}!s<2!}L%!wyMp+01@f~!se'<Q!ww-|!ww%!s,$!u'$!sL'!ww2!uv&!sq$!v[<}!v[1}!v[2!sc&!v^:!sc0c!sc0z!sc,!va7}!va0!sO$!vN+}!vd,!s?5!vgWA!tW&!sh%!vj0}!vj%!s,$!u7$!sL'5!{aYp+01B!x'&!{g,!s<$!wI;!sT$!wL0!s8+!wO2C!wO;!u[$!wR0!s8+!wU2C!wU8!sT'!wX1C!w?'!sE'!w[-!sB4!w^WD!t`&!sk+!wa/!s:&!v,&!s0$!uL'!sX-5!{W:D!vI?B!vI4B!vI6D!vI<B!vI4D!v,/B!vI1!sB4!vIWE!t`&!sk+!vI3B!vI+B!vI+B!vI+B!vI/!{6SFp!wr+!{91F!w'?D!w'4D!w'6G!w'<E!w'4G!vg/E!w'1!sB4!w'WH!t`&!sk+!w'3E!w'+E!w'+E!w'+E!w'1!u\-H!u\<F!u\4H!u@/F!u\1!sB4!u\WI!t`&!sk+!u\3F!u\+F!u\+F!u\+F!u\,!y_SJp!w'+!y_%!v>'J!v><H!v>4K!uz/I!v>1!sB4!v>WL!sp$!sk-!v>3I!v>+I!v>+I!v>+I!v>/!u--L!tj/J!u-1!sB4!u-WM!sp$!sk-!u-3J!u-+J!u-+J!u-+J!u-'!xDSNp!vS+!xD%!uh'N!uL/L!uh1O!sB/M!uhZP!sp$!sk-!uh3M!uh+M!uh+M!uh+M!uh,!te'P!te/N!teZ!us$P!sk-!te3N!te+N!te+N!te+N!te%!wMSRp!v0+!wM%!uG$R!uG/P!uGZTp+0!}H+Q!uG6Q!uG+Q!uG+Q!uG+Q!uG'!tGTU!tL$!sm&R!tG6R!tG+R!tG+R!tG+RO1O5!vfSV!uh,!vf%!u%QW!sj$!tO&T!u%$1Cg00kmS21!sG$O1Q1C!sz&!s6+Q1@g00mBS22!t1@!t#&UO1O8p+01X!si%!#UK%!s3$Q1FQ1>!#UH3p+01Y!#WS@!vz1V!vz+V!vz+V!vz+V!vzWZ!u%-<!tO%f0Q!v6%Y!v62Z!v6'Q!v1IX!v1'[!sd%!v1-Z!v1>\!#Z^A!t`-[!t`RY!t`'\!sd%!t`-[!t`>]!t`>!wi2Z!wi+Z!wi+Z!wi+Z!wiW^!u#-!wi+!uz,]!uzR\!uz'_!t'$!uz/^!uz>`!uz?!tNO]!tN'`!tS$!tN/_!tN>a!tN<!wH2^!wH+^!wH+^!wH+^!wHWb!t}-!|3,!uhL_!uh'!sn$a!uh/b!uh>d!uh=!sf+c!sf>e!sf:!vN2b!vN+b!vN+b!vN+b!vNWf!u5$!tn$!vN/!u$$e!u$>h!u$Ie!u$+e!u$+e!u$+eO1O5f!sZ3f!sZ+f!sZ+f!sZ+f!u\%!#hm1!s_$!#z:%\Q1w!$ET,2S23!x6&!sX/b!sX-!$F$7!#NL,!sM&f!sM2g00nRS24g00ofS25!tp&gO1O1Q!s5%!sW&1S26!t'-g011ES27g011bS28g012BS29!sA%2bS2:!sr/O2O1S2;g014CS2<!sA/S2=O2Q27Q28Q!sf$Q!sa%!tF'O2S2>O1S2?Q!s_%!t_,@O2S2A!td&Dg015fS2BQ!sw$1DQ2?Q2;!#NN&!#FXV!yY$ip+01h!#k]4!wv$i!vu$!wd=j!wdIj!wd9Q24Q!wZ+j!wZ%!wK/!vT6!sO'!w7%CQ!w2+!s<$S2DO2Q!vQ,Q2BQ!s9$!vL&C!vL1!uH7k!uHIk!uHFk!uHKk!uH,E!uH,!s<$S2F!uH5F!uH,E!xl]op+01mp+01l!xl5!v&$m!v&In!v&Fn!v&Kn!v&,G!v&,!s<$S2H!v&5H!v&,G!xJ>!tw$o!twFo!twKo!tw,I!tw,!s<$S2J!tw5J!tw,I!wyZ23p+021p+020!wy5c!sC$!uYE22!uYJ!sO%!uY%K!uY+!s<%S2L!uY5L!uY,K!wP2!tN/3!tNK3!tN,M!tN,!#uX$2N!tN5N!tN,M!w#Y7p+025p+024!w#'!u0/5!u0K6!u0,O!u0,!$mI$2P!u05P!u0,O!{$3!t/87!t/,Q!t/,!s<$S2R!t/5R!t/,Q!v7W;p+029p+028!z8-!ti89!ti'!tf,!s9&!tc3!sE':!sE&!to&!sx4!sF&!s&$2!sf6;!sfB;!sf,!unS!s'$=p+02<!un%!tH1=!tHB>!tH,g016D!tJC5flushp,2ra!tW/,2HHO<!up$!us$1>!sD$!tG$!s0$g017]S2SQ1wQ1H!$m}&!s%+!|A&TO1S2U!s2%VO1S2WO2S2XO2O2S2Y!t,,2Bp,1SO2S2Z!s5$7p,1S!$n`<2!t8-!$$0'2[O1S2\O1S2]!u{$!s$0S2^O2S2_Q2XO2S2`O2S2a!tO'GQ2B!#|?'!v{&7!#|P+23O2S2bQ!u/'c!u//!#t3'!s^,v!s^0d!s^+e!s^1y!s^3!#li'!#F+$!#6Q'2S2fO2S2g!sp+h!sp1m!sp'S2i!ss'!s:&Q1_O2S2j!un&kO2S2l!sd1{!tV3!s7&!wF3!x<%m!vp,nO2S2o!tc+p!s}/g018:S2q!z&$!t'-!s8+Q2AO2S2r!se+s!sb/9FS2t!sb-G!sb$!s8'!#9w%26O2S2uO2S2v!sm+wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~!~2%2YQ2~!}USDp+02Bp+02A!}U$!sk&CQ2aQ2}!stSHp+02Fp+02E!st%!sk%CQ2cQ2|!stSLp+02Jp+02I!st%!sk%CQ2eQ2{!stSPp+02Np+02M!st%!sk%CQ2hQ2z!stSTp+02Rp+02Q!st%!sk%CQ2lQ2y!stSXp+02Vp+02U!st%!sk%CQ2pQ2x!stS\p+02Zp+02Y!st%!sk%CQ2sQ2w!stS`p+02^p+02]!st%sQ2wg01:Q!sT&3HWF!#9L'!$14'!$m\'!{T$!${v+!#6a+6O1S30O2S3!#:5%9Q1!zH$ag01;fS32Q18f!sG$3O2S34fof1p+02_Q!sA%1O2S35f0!tK,FQ35!t?%35Q!%&B$g01<PS36!#9O2d!#9O$S37O1S38!#3C%28Q37!s>%9Q36Q2>O1S3:!sD'?O2S3;g01=5S3<Q1wQ2WO2S3=!#6r&wO2S3>!sU'W!~I&B!~+$!#VA$S3?!s/'@!#4`&!s\$Ag01=]S3Bg01>9S3C!t,%f1O3pB0000i212HapB0121S3DQ3AQ3B!t9'!t-+pB1!sF$EQ!to%!w$%FQ!td+30!td+31!td,G!s/'H!t#&!tO%30!tO,!tI'I!tI0!sk,!tI'Jf1g01>]S3Kg01?7g01?]!u_'O2Q3>eS3LO1S3MQ3Gf4Q!s3%NQ3?Q1A!#Uw$@>S3Og01@^S3PO1g01AJS3QQ!s3'jS3R!sP%BHS3SQ1Af2O2S3T!tJ$BfS3UQ!$,i$S3Vg01CDS3W!s8$g01CbS3Xg01DFS3Y!s;'E1S3Zg01EPS3[Q3[g01F0S3\g01FPS3]Q!sQ&Q3ZQ!sG$Q!sB$G4S3^!sB;XS3_!tt%HCS3`!s1&fS3a!u_$!{=$bg01IIS3c!s9$!#>a46!#>5/3dO2S3eO3S3fg01IlS3gQ!su&!#>y%2S3hO4g01JSS3iO7S3jQ!tq9Q!tl$Q3hg01K3S3kQ!tr$Q3bQ!t]&IO2S3lO3O4Q3iO7O7S3mQ1NQ3[O1Q!v29Q!t=EQ3kg01KZS3n!s7$fQ3e!t2-O8g01L=!si,\O2S3og01L_f0f2Q!yn$MQS3pg01N1S3qO2Q1MQ!s6%Qf0f!y}$qO3dg01O=!~W$Bf1O3O4S3ri224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!{e$5i264__x2!s4$6!zn%!#4,&Ef0Q!wg%sf!#5O$f1!s<%!vg%tO!zb$u!sV,1!sV&v!z|%wQ1Gf2Q27Q3v!s@$O2!|k05!s+$6f0!#5X%;O2p,2spf9O3i277__arith!u-$7i286__sat5!s6$8i29!s6%3!s6$9i2:!s6%2!s6$:!s<';!s<%4!s6$;!sb'<5cstr0!s5$<i2=4cstr!s4$=!uE+!#90$!uH%x!tq&!uN$y!#7;%y!uQ$x!uQ+ei2>1H!sl$>O2i2?2Hx!vw$?!s+$0Q19Q34!#ek-2!#gm:g01O\S3z!#J?]Q1q!$Dd&g01Q1S3{g01Q\S3|!sA-!#6<'!#;1%O2S3}g01R4S3~g01RYS40!{=$|Q28Q1Gg01S8S41Q1qQ2BQ3K!zM%O2S42!$E|+!#;~%!sD%!t%,43O<Q!#:\4b!#:\%44O1S45!#:\+44!s>%6Q3:Q3;Q3=Q3@Q3DQ3EQ3FQ3HQ3IQ3JQ3MQ3GQ!#6r$3OQ3PO1Q!#6]%Q!#69%Q!#6/%!~+Bc!uE,7Q3kQ!#4w+!u8&8!~7&Q3oQ3!yI%!z0%!zF%4Q3}f!yn%7!z'%!zG%!zS/!zI/!z@%!z8%O4Q3{Q3|!ve,p!s%7xO1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?!#@6%!#@M&!#Oi$!v|$@O1S4AO2S4BQ3~Q!xK1Q41!x2443Q4?Q4A!x;&!sb%CO<Q45Q!w_~!w_248!wT,!tQ%D!wOC4B!wO]O@g01SZS4Eg01TgS4Fg01UC!#5w$O2S4GQ1qg01UcQ1>!}O%2sp!}T1O6S4Hg01W<!#6V%2BQ2BO4S4IO4S4JQ4FQ4G!w6+4HQ4IO4O2Q!~Uex!y_'qQ1xO2Q3>!xZ:!}z$42Q1xQ1w!}e'wO2S4K!}`8c!}`'LO1S4M!}`-L!s>%N!y#~!y#1!}U/!u$$O!}PD>!}PexQ!|k+w!zG&P!vz:!vq$4K!|L&!|A%MQ!v@~!v@3OQ3kQ!|6FP!|6_Q4EQ!{2,x!{,o49!{,,49!#:H/!#]['4QO2S4R!{EB49Q4Q!#4o&!sX$SO<Q38Q39!zn~!zn<!tQ%T!w_DR!znd49!zn+4Q!zn&U!vK9!vB%4S!zn/!v@~!v@6T!znJU!znl49!znp:!zn-:!zn,^O2S4V!zaC:Q1^!#7$&!sX$W!#7$7e!#7$&XO1S4Y!#7$,X!s>%Z!#7$~!#7$;!u$$[!x%DV!{8e:!#7$+^!{8&\!{8:!vq$4W!#7$/YQ!v@~!v@3[!{8J\!{8m:!{8p;!{8-;!#7$-2[O1S4]O2S4^!{@C;Q4]!#6{&!sX$_!{@8f!{@'`O1S4a!{@-`!s>%b!#7R~!#7R;!u$$c!x1D^!{@e;!#7R+]!{@&d!{@:!vq$4_!{@0aQ!v@~!v@3c!{@Jd!{@m;!{@p<!{@-<!#?B/SO1S4eO2S4f!{@C<Q4e!{@'!sX$g!{@8!$7z%S4hO1S4i!{@-h!s>%j!{@~!{@=!u$$k!x1Df!{@e<!{@,e!{@&l!{@:!vq$4g!{@0iQ!v@~!v@3k!{@Jl!{@m<!{@p=!{@-=!#7Z/TO1S4mO2S4n!{@C=Q4m!{@'!sX$o!{@8h!{@'pO1S4q!{@-!#{8$4r!{@~!{@=!u$$s!x1Dn!{@e=!{@,m!{@&t!{@:!vq$4o!{@0qQ!v@~!v@3s!{@Jt!{@m=!{@p>!{@->!#7Z/5O1S4uO2S4v!{@C>Q4u!{@'!sX$w!{@8i!{@'xO1S4y!{@-x!s>%z!{@~!{@=!u$${!x1Dv!{@e>!{@,u!{@&|!{@:!vq$4w!{@0yQ!v@~!v@3{!{@J|!{@m>!{@,g01W\S4}!%RLEp+02kp+02jO;S4~Q1!%vFOp+02m!si$!$Mf$2j!$S?&!s0%c!s0+d!s0&O?S50!t4$!$Ca$e!sH+!$HT+S51!sH-f!sH+!$C{+S52!sE']!sE+!%p#+S53O2S54O2S55O2Q4}!%Q/1!ul%!uP'!sg$!%Q5+!sC,!s?$4S5!$to$i!t8+!%$6+2k!%AQG!us'2S57O7S58!uV-t!sI49Q1_O3S5:!sL$!%>++!t>$O3S5!%WD$k!tw+Q1lO3S5<!s=-!%>;0S5=!$Y742m!#rJ9S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5D!yx$X7!vp3!v?$l!vz5p!$2=&gQ!#ws&p,1S!$,0$Gf0!$<o'lO2S5E!$-+$B!sn$f!v/$F!t+$f2f0O2S5G!$,e'f2O2S5H!#w|$!&1&%5I!#6:5!$N3%S5JO1S5K!#6:+5J!s>%L!~xAp-0!u1$!$%t%YNS5MQ3Pg01YnS5Ng01ZZS5O!sD%[CS5P!~d$9O2S5QQ!s?$Q!s:%1xO2S5R!s4'qO2S5SO3S5TO3g01[lS5UO2Q!t,$Q5N!sb04:O2S5V!sv1!#v4&S5WQ5SO3O3Q!sh$!#4n%O3O3S5X!#4u+RQ1A!s+7Tf3!#5:&O4S5Y!s5/!s23!sd5!sD%f3Q!$+Z$!}5$ZO4S5[!sb9!sV2!u6$\O4S5]O4O4!#6c+X!#6c8!$%P9!#vG?!$&Y$aQ1AQ2UO2S5^Q3eO3S5_Q!$'j+!$Ch$SO1S5!#U:$5a!#7j'!t+?5aQ!$'e'5^Q!$'Z05b!$'Z+!uGn!u$%6O2S5cQ3gQ!tyQn!s2$c!#yW&^O2S5dO3S5e!u/+!u+Bg01\XS5f!u1V!tK%_!wG&g!u4$c!u4Ie!sS$_!ts4g01]<S5h!sb7f5O6S5iO8O8O8!#<{:!$,V$!$,N$i2@4__x3!s4$@i2A4__p!$,x$A!~j/!#48%3sf2!#4z$2Q!$,\%5j!sB%f2!{s%kQ1Gf3Q27f2!w3$!$;B%]`S5lQ1!$G/$Ef2!$'d$5m!s-$!s`%n!sE%f3!s^$Q5mO2O2f6!#7W'!s+/!$-A'!s+$@!s+$Af0g01^:S5of:!#xh'f7f9fBO!#?^$7i2B7__sat0!#?W$Bi2C!s7%1!#@-$Ci2D!s7&1!s7$Di2E!s7&!vd%E!#@+-Q5oe!s0$>i2F3Hin!vY$FQ1LQ5FO1S5pe!$,^-g01^WS5q!#9;$!#:o&e!#7o5!$dJ%S5rO1S5s!#7o,r!s>%t!#CiL!x7&!#Co25\!#4,v47Q3gQ3b!zv&S5uQ!zj:3O6S5v!}4-5u!zsHAS5w!zZ'!$LH%f0O2f!$L{&Bf1!$4[5AS5xf0Q2`p,1Sf\O!s~%!#EeSS5yQ5sQ!wE9<Q1w!$6a$5z!$@w+1I!#MG'!$EK%!sH${!$A&'5|!s/'}!$A&/1I!$A&35~!$A&/!sk,!$A&%60!xs95|f7!$@m$61!y$v5v!#5^F3bQ5dO3S62Q3gg01_gS63!yJ$OQ11Q2VO1O3S64!#7>5!t'?!su$Q!sp,8O3S65!sk'!yhH!ye+f1!#43%0!#43$!$R\$!s:&1!#94$66!w>3!yx&f0Q2Z!yu$_!yu'i2G!$:d$!z#%G!z,Gi2H!sZ%6!s6$H!s`-!zC'67Q1DQ5E!tW$eO?Q4}Q56Q5Dg01`J!#Ey6!#Eu&L!#Eu+B!s;$f0O2S68p+02hf1!s4%9Q1K!#4B5!$WI$2S6:O1S6;!#4B+!s7%<O2S6=!#4EA!#9G'!#D#2!#Dl'RQ5W!#Cd+!sM3VQ5T!#D$5!#C}2Tf!#D065Z!#Cs>!s2'!#Bu~!#Bu$1R!&Um$2S6>!#>Y$6?Q3gQ3h!#>YG3h!#Bb+6>!#Bb0!#B_B!#@T\6?!ty$!#8+/!}OH?!#@Q6al!vxm!#3c&!$L%2RQ!&TK+S6@O2!u4&!w+P!t'5!&Uj-!s%/2Q2\O1S6AO1!s$3S6BO2!$Jx-6!#C#J!#Bw$Q!#Bf15m!$IN/2!#9I$6CO2O2Q!#BF-3!#BF$6D!s-&E!#;l&66Q6DO!$kL,7f2Q6@!#Bj$!#CI,!u/$!s|$o!#BgFf0!$I~%p,1Sf7fAO!$Ik$!#5U$B!s+$C!s+$D!s+$!#B'01L!t\+p,1S!t^%!#EG'!s;'!t`&O1!#BX%!#B?-Q5yQ67O:Q56eQ4}!#Wr,5Cp+02HQ4}Q58Q5Bg01bPQ1AQ59!vv$!#X6&!%|o<f0!#X5/k!}w%FO7i2I1z!tN$Ip+02D!#\\$1cO6!s},l!#Y5?57O7g01bl!sT&jp!#\^&!s^A6Fp+02h!y/,!sS'!#Vq-!sh-\!sk,_O2S6!$|W%!#8Z%lf!uH$H!#8f$2!sj$!#Vd7!${x%S6IO1!#8T,IO1O2!#V^L!wC$!#T_?!#SC%4!#7e+4!#Ti,6JO4f4Q5\!s,$!se@SQ1Af4O2S6K!sS%!sk,L!sb,!sV,TO4S6MO4S6N!#8\D!#RT~!$m8%[O1S6O!w:%P!#RaY6Pg01d?S6QQ1AQ48Q!s/%!t6&SO2Q4[O3S6RO3!#9F~1AQ!#Rf$6P!#7,H!u3&Q6R!#7e$!#Rq5!#K$:6O6S6S!#RlL!#6k$i2J4__x!s@%J!#DO0!#Rm1v!#6++1Ef1!#7,%TO2O2S6U!#Rw%3!z8%VQ1Gf4!#R?$!}?/\f1!$7'$6W!#5/%!#7i&6E!s`%X!#7G%4Q1\f2!sS&YO2!#7h%f7!#S%KJ!#F#'5of:!~w+!#i_%!#g~&f7f9f?O8!#7`M!#Re'!vM$FQ1LQ6HO1!#R[/Q!#RV$!&6=,6G!#R[8!%5]%S6ZO1S6[!#3i,Z!s>%\!#oF~!#oF/8Q3gQ!$V9D!$n0-!$Vp&!#oXZ!ue$8!#cw'!sx-eQ6[Q!usP5wQ!#RU$!#jF+fM!#RZZ!tL<5zQ5}Q5~Q!#Q5<Q!#Q--1!#Q143V!#Q1Z!~Y94O6S6]!#DgI!#5`%h!#5X%^!#3o$!#Q?S!sv248Q6^!#Kc$gQ!#QGP6!#3|3Cf!#Q<&0Q6W!#QP4!#3X,6Y!#3J$!#QZ66!#Q`+i!$uc,!y2+PO4!y2-G!y8L!#Q[5f0O?i2K5Hpend!s9$KQ58eQ4}Q5:Q5Ap+01c!s4$;Q5@g01db!#r_/!#Qs%+02@g01f5p+02iQ1[!sB1gQ1AQ68g01gI!#wh<f1Q!#R3$6;Q!#QYC!#^x4!znY!$n_+!#;k:!$nv]!#NB+O7Q6]!yn[3uQ5lQ1CQ!$la%f1O2!#Iz$!yQ>!sX%!#u2%!$E2$f;Q2_!#;=$_!sF+!%1`'!sK-b!sK%`!sK-v!sK4d!sK%a!sK-y!sK4g!sK%b!sK-m!sK4j!sK%c!sK-{!sK4o!sK%d!#KC&!%/q&f;O2S6e!sL&r!#=4&!s$'f;!$oZ&!|B/!#6NN!tc%!#w~%!ss$O!#><&!v~+!#Lm+!v~&f!v~6!sK,!v~&g!v~6!sK,!v~&h!v~6!sK,!v~&i!v~6!sK,!v~&j!v~6!sK,!v~&k!v~4!s=$l!sL&!v~4O2!#?:%O8!#?,-O6O6Q4}Q5<Q5?Q19!vJ,Q3!#Bl$Q33Q!#|L$p+02g!%'3$>!#]s$O2!#?y0<!#4?$=Q5>!sr+!#@/+!sw-!ua%!sw-:!sw9=e!$#g$!sP-9!sP7O4!s$1Q4~!tY%0Q55g01h[!$6r]p!#PM'p!$-2Np!#ao&]!#6Y0j0p!$/C>!sg&lO1!#6f~!#6f]m!#5xmQ!#IU$!#5yD!#5_$!#5@$!#4y$!#4Z$!#4;$!#3t$!#3c'!%<o/!%Dk23!%Jc'!|15!#43q!$|''1?!t-%!tz$f!s+$g!s+$h!s+$!~t$!~U%!~6%!}}+!u@/6<!u#5!~4,:!{u/f8Q!#Mm'!#5,'!#Wk+b!tZ%FQ5GQ5IQ5KQ!$-HNQ!#Vh65\!#V475Zf4Q!#U}2f4Q6M!#g@F!#Ubx6>!#UJZ>!#Eb&OQ3hO3S6mO3S6n!#U5~!#U5&>!#gJHn!#U&:!#TgT!s+$!#T_9!#T<$!#T33wf!|b+!{2$!#Sq-Q1wf!s@%!#SnZS6o!#Sq'!{:&!|l&e!#Sq-A!#Sq_!$#I1!#Sl%i!%M=/3eQ!|l,v!|l4d!|lu!#_90!s<'6J!|d/!|f%!#_H~!#_HH4@!#VT$p!|t[pQ!|f%q!|f~!|f+p!|fIq!|fyQ!{9-v!{9=@!{9yv!{9:y!{94g!{9{!#9,$!#8g,!{@&!#gn+!{K%T!#C]%!{A~!{ADR!{A+r!{A[r!#97,!s{%4O2O3O3S6s!{T~!{T+r!{TIs!{T~!{T&y!{T0f!#dZl!{T<!%\f&2f!{T1{!{T4o!{Ta!{Q5!$EM+!{a/[f3Q5YO4f3Q!$EVH!{D~Q1RQ!#oy&t!{D[t!$C\&nO2O3S6u!{9~!{9+t!{9Iu!#oS;i!{9X!#AI0!$BU$!$BL0n!#A?+!$B'-n!$B'Y!|F&!&Kv+!$B'%=!$B'&!|<q!%dL&2n!|<0!%b{'!|=-v!#@~{!#A254Q5Z!#Jl3!#97?!#z#,V!#9<~!#9<H2]O2S6v!|q[v!#BF+!$P8$O3S6w!|v~!|v+v!|vIw!#KG~!#KG+!zL%3s!#y$+!$Lo$!s?%f2f4!s>%4!}C$f3O2S6x!}E5!sM$!}D&!#xF[2u!{},!}N,;!#:dw!%m3+2u!}O1q!}O5r!}Od!#KRD5!s6:6Kf2!#Kb-O4!sQ,!sm9SQ1Af5O2!sP$5\!sW/!sK+5Z!}x~!}xJ6AO2S6y!}x[y!#u/&!}~%TO2!~x'm!#D9&z!~-~!~-+y!~-IzQ!$+SP!$<;%!~FUi2L4__x!s@%L!~T:!$<`,!~?+!$<V%!~W%4f!%lX$f5!#Vv$27f1f!#^j'Q5!$<{,4!$<s%{!$XC$!s^$!~t$5Q6xO2Q6{!~u$8!~uRL!~{2q!~x/Q2@Q2?!~~$<O9!~~w!%yo-3ep+02eOOQ4}Q51Q54p+02Y!s4$2Q53p+02Up+02!#Mt%O4i2M3A0!#4g$Mi2N3A0!tn%Ni2O3A0!$Lr$Oi2P3A0!$?2$Pi2Q3A0!#d^$Qi2R3A0!xY%Ri2S3A0!xl%Si2T3A0!$Zd$Ti2U3HFM!s3$Ui2V4Wlbs!s4$Vi2W3HIN!uN$Wi2X4HOUT!s4$X!#lg$n20010!s#$12!s/&!sF$>i2Y5Hstrm!s5$Y!sU+1!sU;Z3HPB!s3$Z!sSE[3HHD!s3$[!sSE\3HPV!s3$\!sSE]2HW!s2$]!sRE^2HS!s2$^!sRE_3Hsp!s3$_!sS?!$^n$`3Hol!sS$`i2a3Hao!s3$a!w;Eb4Eout!s4$b!sTEc3E!$_~%c!u8Ed2Lh!s2$d!sREe2L!uc%e!sREf2Lw!s2$f!v7Eg2HC!sR$gi2h3HGR!s3$hi2i2MF!s2$i!t?Ej3HAG!s3$j!sSEk3HR!z$%k!sSEl3HR!tn%l!sSC!wcEm2Z!xe%m!sREn2Zi!s2$n!sREo2Zs!s2$o!sREp2C!xb%p!usEq2C!xb%q!sREr2C!xb%r!xbEs3_H!$kL$si2t4Epb!|%%t!t5Eu3_H!#z9$u!sSEv3_H!$lN$v!sSEw3_H!s3%w!sSEx2_H!s2$x!sR'1!ud<y4HGR!s`%yi2z2MP!s2$z!t4E{2M!#4<${!sRE|4Hag!|?%|!sTC!s+$K!szE}5Hlen!yq%}!sUE~3Har!s3$~!sSD303HscpB0130!vaD314Elb!tV$31i323Eh!s3%2!{VD333Ew!sS%3!sSE42HR!sR$4!sRE52HB!sR$5!u6+0!u6;64HGR'!sT$6i373HF!uq%7i383Hag!s3$8i393HDI!s3$9i3:2!sL&:i3;1X!s1$;i3<2m!sp%<i3=1m!s1$=i3>2m!{Q$3>o").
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
  intros regs m1 m X b c1 c2 ra' HDI HRG P10 P11 P1 Hret Hb Hp0 Hp2 Hc1 Hc2. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16.
  apartF 1%nat 5%nat A15.
  run_open_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 32%nat); (11, EVar 36%nat)] 40%nat
    [false; false; false; false; false; false; false]
    [RVal (EVar 38); RVal (EVar 37)]
    [(36%nat, 2 ^ 16); (37%nat, 2 ^ 63); (38%nat, 2 ^ 62)] [b; PB; ds_pending X].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  clear_aparts. rewrite P1 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KPending; KPb (ds_pending X) c1; KPending; KPb (ds_pending X + 1) c2].
  ex2. split; [exact Hms|].
  split; [lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
          unfold psm_st; st_close idtac|].
  split; [hregs_via HRG Hfr | fr_weak Hfr].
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
