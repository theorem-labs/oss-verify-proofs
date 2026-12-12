                                                  
(*                SPEED edition (             ,           ) of this       text: proof-only (    ): its slow runs over a text-local symex_open (E1/SymEx2Tac.symex word for word, its `run` written E1.SymEx2.run, its five side-condition asserts left open, each closed in its own sentence by symex's own tactic and run_gen's tail; run_open_gen = this text's run_gen over it;                     ); statements unchanged. *)
(* [comment removed for export] *)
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
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_2 () := KReplay.lz_vm "#$w3C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U9DeflKit6u2DI!sod6uApi8DEFL_K6u!sui9!su$FR6u!w025Logic2eq00C8!w$UPropExec4getrK!xVD!yk>1Z!yd/!tj-4True01C!t'@4BvWfC9!u7T2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!t/Y8DSLayout6p_strmC!{0r9ds!{'$us!xJ9or!|n/!w>60!w\@1C!s|73not!u?s;cs_avail_in!t&s7!vC$rm!vA83and00!xi<2le!sB>t!yI=pow!u>s<!vB+ou!wGt:ds_pending!t%tcs_next_in!vN=add!|qZZ!|q&5zp!t0@opp!uPs=ds_last_flush!u6Y7BitsLib2BR!#8>^6Segs6u8s6u_segs!#:riFd!vo=mul!vos>ds_lit_bufsize!u;jRZ!#6vvwind!~Cu7ds_prev!s~whead!v$x_!wsZ!#5E@ds_hash!t'$!#@I9x00I!#@IT6CatSim6msteps!#A4amkst!}of7s6u_romC<!sq]8!#Cz$_23FXG4Walk7prob_pc!}^tset!#5P-:!u'e15HREGS!#J+;4bool00!#6cX9!#Co$Tac6reg_inK!t5<list!#Ee3!sF31K!tuA2!#8Z`6BR_out!#EJa;dsl_scalars!sqb:dsl_arrays!yaf9TreeM!s0$tree_len!toc9dsl_pendA!soY6MemRel9!s7$!wB]!sm&6mapped!uJb8dsl_SIZE!snb=p!#C`&_bufK!#SuB2!uq`5cell!x<c8p!#<L%!t{<3na!}\?!sE$1!zif6ZIface7arr_len!sxrget!#Pfdprev!slehea!#HOb;z!#3vc!sq'9zsl_inpu!#<I_<DeflBlkApi6u:zsl_outA!#YNeKit6u6RZmisc!ssi3CST!ual5rod!u\k3GDo!{\m3arr!#?rr8cs!yA&!#Kp:6of_natC!#5P;length!tgs:cs_out_rev!#Y>76eq_ind!wni<region_fact!}4c6zp!#VaY!tg69dsh!#DTd!sv,8!#<J$_iC4!x]&9micromega;ZifyClasses;rew_iff!wE7Peano2lt!siB5mkrelI!#9[?!#\%34Znat5Nat2Z6inj_lt!#ca72eq01!sb>9is_nonneg!{=<>pow_po!sN'!#M97!#dp$!#]v<:pow!sf9!u^,:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xl$!#li=!#H4$0K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#MOA1!sxA=!sx0C!xo<4find!#8>;3fs!#8[,5Lists7ListDef3nth!x;=prod!#Q:W3D6S@!#=:,_free3ZRFK!t:A1!u;=snd!#p#@;bv_unsigne!#9[d6uApi5dpu_S!sri8dpu!#ozZ!su66dpu!#mRX!ss;za!#FCcp_zalloc!tdof!tdb8zp_zfre!#e3_!#ZS'9frame_img!#F<k6zrh_S8!#CT<modulo!t>l9zrh!zG$8!syl7zrh_PB1!swl5zrh_O!v1=eq_dec!#4f16Specif7sum!#^z$!#?o8or!#]e3!s@,2!z+b<zsl!#r[$!#YJb4cell!t\g!#y]'!#RLe!#u,B7add_0_r!t:b=!u-,!#Hfa4DS6u<ds6u!#x<]!st1?!st$!#u]b!xT&<cell_read_at!#k^^3rdn!#^%C1!$5n:?!s<26BvBase=bytes_le_to_Z!xd<=mod_pos_bound!#@459SatDivModCZ_mod!#HP%!s,&!#CgD7!#m<p;sx32_of_mo!#[JY!$/o,6szwrap!#OSiapart_ij!teZFillWinMem5!sp$!#C@j:zr_!#Sw$s!xt<8eqb_sp!#7=3!zE,7reflect!#Ml=3eqb!#V;78!#V;$_rK!#FG96Forall02I!}FY!x@%8sidecond!#q0Z!sn+c_deno!#8RY!#qv+3mkE!#G:<app!t/c6NoVa!#i8Z!sm,2F!#tYc3F0'K!x'i1K!$D/?5Instr;branch_!sX$5K!~gc4e!#QB$!sni2!v$j5!v$T1!#W+?2!#VfE8!sJF5!sJF3!#8hD2!#UQH3!#85c2ed!v6@!tzF3!tzI1!#5s;9mod_small!#`WA9and_morph!sOB6eq_iff!#6p8!#b'$f!t;C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#c%Dapp!vg6!#_Z:!y7E5Psatz06!sOK2!tLN1!{LF7!#cO75False!#L2-!#;581!#:E_9scs!#:Fh=!t^%_of_rev!#Mv73and!t~[!t7,7pins_okI!#6fh0!}nE4!#3Cdvv!umc8vb_go!#=?e8f!soj7rg!so$!#BN_6!#E+$00K!slg!{sa7flat_ok!sk`6sok_ok!#N#J>Riscv!sE+8store!tR\!wc,>symex_!su'!#3i2!#ro%e!#r,Ee!#78A7!#s~%!#ZK<to_na!#3gc8!z,&!zvd;!v9&ou!#z&`!#aJ'4dfCu!z~`9sym!$_C%!#Dnj<!}Masentry!}Mc!sl&1I!v;j!#NR`3run!ySd!uH$!t]%!$[o=N00!#nj@5bv_eq!#4]`regs!#4]d_reg!#8Zdchang!$=XZ!sn-sr_pi!$@lZ!uJ&5sr_id!v5ainv!vyc4s_pc!sh`9mem!#B|^!v-+_log!#b;U7CatExec6wbytes!#asRZ_to_le_!sc%!#6hf@DI_s!$M_-!$,A9x!$e`98eq_tra!yvb6s!$?p$!t079False_in!{qd:!$N7$_sub!#JcE!#L+K4!#Fn=3Pol!$n6A3!#VMS2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma szwrap_congr : forall k a b, 0 < k -> (exists q, a = b + q * 2 ^ k) -> szwrap k a = szwrap k b.
Proof.
  intros k a b Hk [q ->]. apply szwrap_of_mod; [exact Hk|]. apply Z.mod_add. lia.
Qed.

(* [comment removed for export] *)
Lemma rank_chk1 : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 -> 0 <= szwrap 64 (szwrap 32 (lf mod 2 ^ 64 + 1073741824)).
Proof.
  intros lf H.
  rewrite (szwrap_congr 32 (lf mod 2 ^ 64 + 1073741824) (lf + 1073741824)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 32); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap64_32_small by lia. lia.
Qed.

Lemma rank_chk2 : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1 - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9) mod 2 ^ 64
  = (szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1) - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9) mod 2 ^ 64.
Proof.
  intros lf H.
  rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  assert (E2 : szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1) = lf * 2).
  { rewrite (szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1) (lf * 2)) by
      (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
    apply szwrap32_small. lia. }
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) 9).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = 9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1 - c) (lf * 2 - c)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite E2. rewrite szwrap32_small by lia. reflexivity.
Qed.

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
Lemma zext32_small : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof.
  intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma sx32_of_mod : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof. intros x Hx. rewrite szwrap_mod by lia. apply szwrap_small; lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition prob_pc (X : deflate_state) : word := if ds_pending X =? 0 then ((waddr! (AddrU.f_deflate + 0x14c)) : word) else ((waddr! AddrU.f_flush_pending) : word).

Lemma prob_blk : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  (flush = 0 \/ flush = 3 \/ flush = 4) -> (flush <> 4 -> ds_status X <> 666) -> (cs_avail_in (ds_strm X) = 0 -> flush = 4) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x84)) : word) m s6u_rom) (mkst R (prob_pc X) M s6u_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ HREGS R /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 12 = zw (ds_last_flush X)
    /\ (ds_pending X <> 0 -> getr R 1 = ((waddr! (AddrU.f_deflate + 0x110)) : word))
    /\ (forall r : reg, reg_in r [1; 9; 12; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_2 ()) [] "#BElp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006WS1Dg007fS1Ef2f1f0O<g0096S1F!tJ%9PS1Gf4g00:QS1HQ!uT$;4S1I!tY$S1Jg00;RS1Kg00;nS1LQ15Q1JO2dO3O2g00<QS1Mp,1SO1O3Q!s~$Q1Gf5Q!st$Q1I!v3/NQ1KQ!sj&N!sj&Q1Mg00=US1O!u/$!sY$!vH$PO2S1QO1S1R!t%/6!t%1!w[$SO1S1T!t+-T!t+0>2S1Up,1p!tU%V!su/7!su-1!su&WO1S1X!su-X!su,p,5flush!uf18!sl12!s+$!ul&YO1S1ZO1S1[!sy-[!tp0?8S1\f5O1O1O3g00@RS1]Q1Fg00@lS1^!tD'g00AJS1_O3S1`Q!sI$Q!sD,!tM'!tG&aO3S1b!sI6!z[$cO3S1dO2!x5$AhS1eQ1dO1S1fQ1e!s[%Q1\f8O1!w1'!uO+!s/%!w;$g!u%$!s$&S1hO3O1!zv%!si%g00BAS1ig00C]S1jf!{H$Q1_O3Q1d!sP%g00E5S1kg00EPS1lQ1_Q1\f9O1!tj$ElS1m!s7&g00FHS1nQ1N!uc'!s%+!ul&oO1S1pO1S1qO1S1rO2S1sO2O2Q1kQ!t'&iQ1jf:!sV%tO2Q1mQ1tQ!sM-mQ1_g00FeS1uQ1jf;!sR%v!sR&vQ!sy2g00HBS1wf<O1!sJ&!s2$Q!ty0!t_$xO1S1yO2S1z!si%!sf&I]S1{Q1jf=!vk$2Q1mg00K8S1|g00KUS1}!~B$O1Q!sN%>!sN'zO2!wy-!uR$?!w++O1!uD%Q!se+O2S1~!wj'kQ1lg00LZQ1s!v}$M7S20f@!u='!s2%!ue&f@Q!#4'GQ1DQ1EfCfBfAO<Q!xH$NUS21g00OVS22!yh'!s%+1!#6I6!s;+ZO1S23!z$024O1S25!s:/O1S26!t$71Q!sO57!tQ:1Q24!sR1O1S28g00Pb!ud=O6S29!v11g00QkS2:g00RHS2;!sV$O1Q1cO2S2<fCfBO;!v9%SgS2=!vuMDfCg00U0S2>fB!wz$VJS2?!s2&WbS2@fBO1Q1jfBO1O?!xS$!}B&Y:S2A!sD$2A!t`&O3!sG/ZTS2B!sG%B!sG-!yq$2;!s?%!uB'O3O2!#3F%\1S2CQ1>Q1>Q2CQ1B!s%$kg00\KS2DQ22g00]NS2Ep,2fxfHQ1HQ1<!wK1!~'/!s52!s8%oO1S2F!we3!wq1GQ1KO3S2HfFg00^OS2IO5Q!tF'1g00_ZS2JfEO1f0Q2IO5!uw&!{?NGf0g00a0S2KfE!#8_'2!{Q'bOS2L!sh,!sE%!sf$f1O5S2M!w7'=Q1Gf1!#91&[!u0&NO2S2OQ1MQ1\fE!uN$3!sX9T!sX&PO2Q1VO3S2Q!sO9X!sO&R!#:a3S2S!sY9IQ2FO1!s^&TO2S2U!ta$iQ1j!td&!tf<!xC%YO1S2VO1S2W!sm&XO2S2YQ1MQ20!uP0!#4k'wfE!#4f,!t#'2!t#-3!tc+ZO2!y\4!#3N7!s%/p!yD1[!yW5\!t,&]O3S2^!#5~&6Q15O1S2_!#='$cZS2`g00d:S2a!x|$eAS2bQ2_Q2ZQ!s/%!#>P/7O1S2cO1S2d!t-&e!sM&2X!s/'T!s_4p!uc&!s?42Q!ss%f!v++gg00eaS2hQ2_!}Q$!s$&S2iO3S2j!}]$fAS2kO3S2l!v{,3f1O2S2mQ1GfJf1O2O3!uk%i201rpB1120!~F%!s$/i211MpB0121O2i221R!s3$2O2f0Q21Q22Q26Q27Q28Q!#5q2Q2<fEfDO;Q1kQ!#5PNGfFQ2>!y9$2?!s,%@!yG%!zQ%!#5A+Q2A!sF%!#5<5Q2B!sB%!#576E!#576!tvSHfGQ2>fF!tv%!s,$@!s,$1jfF!tv4F!tv>F!tv;F!tv5Q!#7$6Q2D!wR$!#5V%LQ2HfJQ!#5j0Q2JfI!#5e]Kf0Q2KfI!#5`1Q!#5?-!#5#'I!~U,!#4\$!#4/-!#3j-I!#3j4!#3B'I!#3B8I!#3B+!}p+2_Q!{T+!{K%N!{K/!{F;!{A'!{</!xpNJfIQ2>fH!xp%!s,$@!s,$1jfH!xp4I!xp>I!xp;I!xp6!s{/J!s{>J!s{;J!s{3!ykGPQ2HfN!yk6M!yk^O!yk%M!ykHM!ykKM!yk>M!yk9M!ykHR!ykZ!wu+L!wu>M!wu;M!wu4!s]/N!s];N!s]1!xRGTQ2HfR!xR6Q!xR^S!xR%Q!xRHQ!xRKQ!xR>Q!xR9Q!xRHV!xRaBfP!wW;Q!wW1g00fa!#<1CSfRf=!#EJ&gfS2n!sY/fS!sR'fRO8!sK%i1S2oQ22!sB%fRO4!s>%j;S2pfRO1!s5%kRS2q!sM'p!sM,l[S2r!tY+fS!vf$g00mbS2s!sz%g00nfS2t!wn&sfSg00onS2up,1pO1Q2<O3Q1=!wD'A!sr&0O1g011;S2vQ1@O1S2wO3O1S2x!sP+fUf1O1Q!s?%!#@0&31x!wO$3!wK1!tK$!v,1T!v,+S!v,$Q!v$%!s=$fS!uY$Q2pfS!u{$Q!uv%T!sV&!sC%!uq-T!uV+!sf$Q!ug-TQ!ub4!u;/V!u;4!u65!}FGYQ2HfW!}F6V!}F^X!}F%V!}FHV!}FKV!}F>V!}F9V!}FH[!#=_Z!y01V!y0+U!y0/W!y0$V!y0+V!y0/W!sV$V!y05W!xw+W!y03W!y0AY!y0G!tl+X!tl$W!tl+W!tl/X!tl$W!tl5X!t[+X!tl3X!tlAZ!tlD!ztG]Q2Hf[!zt6Z!zt^\!zt%Z!ztHZ!ztKZ!zt>Z!zt9Z!ztH_!zt[!xf$Z!xf$Y!xf+Z!xf/[!xf$Z!xf5[!xU+[!xf3[!xfA]!xfE!tW%[!tW/\!tW$[!tW5\!tF+\!tW3\!tWA^!tWB!z=GaQ2Hf_!z=6^!z=^`!z=%^!z=H^!z=K^!z=>^!z=9^!z=Hc!z=[pf]!xQ/_!xQ$^!xQ5_!x@+_!xQ3_!xQAa!xQC!tK+`!tK$_!tK5`!t:+`!tK3`!tKAb!tK@!ytGeQ2Hfc!yt6b!yt^d!yt%b!ytHb!ytKb!yt>b!yt9b!ytHg!yt[!xE$b!xE$a!xE5c!x4+c!xE3c!xEAe!xEA!t62d!s}+d!t63d!t6Af!t6>!ySGiQ2Hfg!yS6f!yS^h!yS%f!ySHf!ySKf!yS>f!yS9f!ySHk!yS[!x0-f!ww+g!x03g!x0Ai!x0?!sh%h!sy3h!syAj!sy<!y%GmQ2Hfk!y%6j!y%^l!y%%j!y%Hj!y%Kj!y%>j!y%9j!y%Ho!y%[sfj!ws3k!wsAm!ws=!sf%l!sfAn!sf:!xYGqQ2Hfo!xY6n!xY^p!xY%n!xYHn!xYKn!xY>n!xY9n!xYHs!xY]n!w`Aq!w`:fV!#fROqfpQ2>foO1Q2?!s,%@!s,$1jfo!#fR%g011]S2yQ22fqg012`S2z!ti&!#tl%g013hS2{g014GS2|!s8$4fS2}Q1^Q2>fp!$-v$168S2~!s:/O7!w_$!t'+7JS30!t''NQ2{!s%$|O1O1S31Q!sw&?!sc%Q!sr&?!sr98PS32!sr,!se,@!se1@!se-g019VS33!sj$Q!$5x&!v[&1SQ1j!sS$6!sQ%:aS34!sQ$!sH$!sD'!#\J$1;jS35!sA23!sA%=>S36!wmMrfq!sg'<g01>KS37!sK$!vf&!uy&!uA&!sQ'5!y|/!}iGvQ2Hft!}i6s!}i^u!}i%s!}iHs!}iKs!}i>s!}i9s!}iHx!}i[!z5$sQ!|%3!z~'!z:'>fr!z:/!s5&!zy/tQ!{h/!{[/s!{[1s!s`6!{V:!s`0@!s`/!{Q%t!{Q9s!{Q&Q!{L%t!{1+s!{L&Q35!s<2!w=$!{BOuft!sb'<Q!{=-s!{=%!s,$!u$$!sL'!{=1!us+u!vU<t!vU1t!vU3u!vU<!s`0@!s`/!vU%u!vU9t!vU1u!v?+t!vU-!s<1!vUTvfu!sb'!vU0t!vU%!s,$!u$$!sL'!vU-!~jGzQ2Hfx!~j6w!~j^y!~j%w!~jHw!~jKw!~j>w!~j9w!~jH|!~j`w!zO<v!zO1v!zO3x!zO<w!zO1w!zO3x!zO9w!zO1x!z9+w!zO-!s<1!zOTyfx!sb'!zO0w!zO%!s,$!u$$!sL'5!}|7y!uq<x!uq1x!uq3y!uq9x!uq1y!u[+x!uq-!s<1!uqTzfy!sb'!uq0x!uq%!s,$!u$$!sL'5!}@O~Q2Hf|!}@6{!}@^}!}@%{!}@H{!}@K{!}@>{!}@9{!}@Gp+01A!}C`{!yn<z!yn1z!yn3|!yn9{!yn1|!yX+{!yn-!s<1!ynT}f|!sb'!yn0{!yn%!s,$@!v`%!sL%5!|_/!u5%}!u59|!u51}!tw+|!u5-!s<1!u5T~f}!sb'!u50|!u5%!s,$@!s,$!sL&5!{{Lp+01CQ2H!y/$!|%5p+01@!|+]p+01B!|/$!so$!|2G!t@&!|5H!sR,!|88!sq2!|;-!s@&!|>IE!|>Z!yM$!t8$!yP9~!yP0!wG$!y='!u0'!yV&!sB8!y\S!wR$!xU%!sk,!ye/!v3'2?!s0+@!vG+!sX+5!{~-!u-'B!tj/A!u-1!sB4!u-WC!sp$!sk-!u-3A!u-+A!u-+A!u-+A!u-'!{wJG!{w&E!{w9D!{waF!{w+D!{wKD!{wND!{wAD!{w<D!{wKI!{w[!yF'D!y&/C!yF1E!sB/D!yFZF!x+%!sk,!yF3D!yF+D!yF+D!yF+D!yF+!te+F!te/E!teZ!v\$F!sk-!te3E!te+E!te+E!te+E!te%!{'JK!{'&I!{'9H!{'aJ!{'+H!{'KH!{'NH!{'AH!{'<H!{'KM!{'[5!uk&!x},G!x}Z!wN$I!uh-!x}3H!x}+H!x}+H!x}+H!x}&!tGU!w~$J!sm&I!tG6I!tG+I!tG+I!tG+IO1O5!zDJO!zD&M!zD9L!zDaN!zD+L!zDKL!zDNL!zDAL!zD<L!zDKQ!zD[!x_QM!tc$!uL&K!x_$1kg01?US38!sG$O1Q1k!sz&!s6+Q2rg01@dS39!t1@!vM-!st$N!si%!w'%s!s3$Q!$w$'DO2S3:Q1DO!#kR2p+01O!#}%@!ze1M!ze+M!ze+M!ze+M!zeNS!ze&Q!ze9P!zeaR!ze+P!zeKP!zeNP!zeAP!ze<P!zeKU!zeW!sT%f0Q!yy%O!yy2P!yy'Q!ytIO!yt'Q!sd%!yt-PQ!yg=R!$'jB!t`,Q!t`RP!t`'R!sd%!t`-Q!t`>S!$#2>!{G1Q!{G+Q!{G+Q!{G+Q!{GNW!{G&U!{G9T!{GaV!{G+T!{GKT!{GNT!{GAT!{G<T!{GKY!{G_!yX,S!yXRS!yX'U!t|%!yX-T!yX>V!$,dB!tNKT!tN'V!tS$!tN/U!tN>W!$%D<!z~1U!z~+U!z~+U!z~+U!z~N[!z~&Y!z~9X!z~aZ!z~+X!z~KX!z~NX!z~AX!z~<X!z~K]!#7G_!yFLV!yF'Xp+01W!yF/X!yF>Z!$/dA!xG%!sf=[!$/d:!z+1Y!z++Y!z++Y!z++Y!z+N_!z+&]!z+9\!z+a^!z++\!z+K\!z+N\!z+A\!z+<\!z+Ka!z+a!x^$[!x^>^!x^I\!x^+\!x^+\!x^+\O1O5f0!sZ2]!sZ+]!sZ+]!sZ+]!y:$!vU&^!$#P'!tb$!#iT$:Q1N!$ji,2S3;!w/,!sX+?!sX-!$k=7!#jR%!sM-B!sM2g01AnS3<g01C<S3=!tp&^O1O1Q!s5%!sW&1S3>!t'/1|g01DUS3?g01E5S3@Q1^g01EUS3A!sm/O2O1S3BQ1u!s</S3CO2Q1|Q3?Q!sa$Q!s\%!t<'O2S3DO1S3E!s_&!tU,FO2S3G!tZ&lQ1_Q!sr%lQ3EQ3B!y4/!}?Jd!}?&b!}?9a!}?ac!}?+a!}?Ka!}?Na!}?Aa!}?<a!}?Kf!#PMY!{E5`!zD$!{3=a!{3Ia!{39Q3<Q!{%+!un$Q!zr3!z,3!v?+!zc$H!zc,!s<$S3IO2Q!z&2I!z&,H!z&0!uH8b!uHIb!uHFb!uHKb!uH,J!uH,!s<$S3K!uH5K!uH,JO!|JSh!|J&f!|J9e!|Jag!|J+e!|JKe!|JNe!|JAe!|J<e!|JKj!|Jg!y`$d!y`Ie!y`Fe!y`Ke!y`,L!y`,!s<$S3M!y`5M!y`,L!|$>!tw$f!twFf!twKf!tw,N!tw,!s<$S3O!tw5O!tw,N!{WRl!{W&j!{W9i!{Wak!{W+i!{WKi!{WNi!{WAi!{W<i!{WKn!{Wg!y7$h!y7Fi!y7Ki!y7,P!y7,!s<$S3Q!y75Q!y7,P!{-2!tN/j!tNKj!tN,R!tN,!s<$S3S!tN5S!tN,R!z]O20!z]&n!z]9m!z]ao!z]+m!z]Km!z]Nm!z]Am!z]<m!z]J22!z]]!xf/l!xfKm!xf,T!xf,!s<$S3U!xf5U!xf,T!z40!t/;n!t/,V!t/,!s<$S3W!t/5W!t/,V!ymN4!ym%22!ym821!ym`23!ym'21!ymJ21!ymM!sR&!ym;!sq/!ym121!ymK6!#5L_!xG720!xG'!xD+!s9'!xA2!sE+!u>%!xM+!sx4!sF&!s&$2!sf62!sfB2!sf,!yLJ8!yL&6!yL95!yLa7!yL+5!yLK5!yLN5!yLA5!yL<5!yLK:!yL[!w~14!w~B5!w~,g01G0S3XQ1!#NW/26!sg%^!$Au$!x%&!$X%9f0!$Wt'!wL$!t&$7i241z!tr$4frQ3;fEO6!st,7!$Xw<3;!su0!tX$O7Q!tr0?!t7+!tr09!$N11!th,!sW$8!sq%!tc&o!#Gb+fB!tj/8!$Nw3!sN'!st07!tg7@!t6+!tg0:!$EU1!tg,!sW$9!tg0l!#@r+f?!tg/9!$FC3B!tg2!tM,O7g01GL!|NC!|4%p,2ra!|[/,2HH!|G%!~t&D!sD$!yj$!sN&zO2S3YO2S3Z!sN-_p,1SO2S3[!s5$|p,1S!%g};!s+&W!|f&!s$0S3\O!%l6$S3]O2S3^!t4'mQ1_!yT+!{L%1|!ye,3;!s^&O2S3_!ti/!xE+!s[+!xV+!s[0`!s[12!s[3!wJ'!#_|%!#Ef'2!sj-a!sj0!$l9&!t|,!$lJ,!s[,b!s[0!%wE'2S3c!s^&!s:'!vq0!%f}&S3dO1S3eO2S3f!vY&gO2S3h!s~/g01H_S3i!xt$!t+%j!uP'!s;'Q3GO2S3k!th+l!te-!%pB,3m!wU$|!s;,!{n&3>!v+0nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO!$2q$ZQ3u!#9CI@!#9C%>!#9C8=!#9C`?!#9C'=!#9CJ=O!#9CL!sR%!#9C;!sq-!#9C1=!#9CJB!$1[Z!wI$1kQ3^Q3t!wRJD!wR&B!wR9A!wRaC!wR+A!wRKA!wRNA!wRAA!wR<A!wRKF!wR[!wI$1kQ3_Q3s!wRJH!wR&F!wR9E!wRaG!wR+E!wRKE!wRNE!wRAE!wR<E!wRKJ!wR[!wI$1kQ3`Q3r!wRJL!wR&J!wR9I!wRaK!wR+I!wRKI!wRNI!wRAI!wR<I!wRK!%hFZ!wI%1kQ3aQ3q!wRJP!wR&N!wR9M!wRaO!wR+M!wRKM!wRNM!wRAM!wR<M!wRK!%f,Z!wI%1kQ3bQ3p!wRJT!wR&R!wR9Q!wRaS!wR+Q!wRKQ!wRNQ!wRAQ!wR<Q!wRK!%e,Z!wI%1kQ3hQ3o!wRJX!wR&V!wR9U!wRaW!wR+U!wRKU!wRNU!wRAU!wR<U!wRKZ!wR[!wI$1kQ3lQ3n!wRJ\!wR&Z!wR9Y!wRa[!wR+Y!wRKY!wRNY!wRAY!wR<Y!wRK^!wR[lQ3ng01Ie!#Rod!#RD$!v\'S3vQ1l!s6'Q1I!&Fn$3wO2S3xO2p!#G;$=!wnP]!xy&>!w{$O!$2Z%!s0%@!s0'!w:%[!%|$&!#U|']!%3JD!t,$O1O2!#Y`/\!#Ww%!ss1!%$S9!si4?!si>!$vy8!si4@!si2!$nI&2]!$nI7!sT'!$nL/2]!sI$!sE-!$e|+!sB5!zK$!$W<P2^!t`&!sk+!$\u12!$8/'2!$8/'2!$8/'!sX$!%<HRp+02b!~x&`!~x9_!~xaa!~x+_!~xK_!~xN_!~xA_!~x<_!~xKd!~xZ!ze+_!|EI^!|E4^!{Z6`!|E?_!|E4_!si9!|E=_!|E4_!|E6`!|E<_!|E4`!|%/_!|E1!sB4!|EWa!t`&!sk+!|E3_!|E+_!|E+_!|E+_O!%=P:!t'$!w6?`!w64`!w66a!w6?`!w64`!w66a!w6<`!w64a!vr/`!w61!sB4!w6Wb!t`&!sk+!w63`!w6+`!w6+`!w6+`O!%>1Rp+02f!#4S%d!#4S8c!#4S`e!#4S'c!#4SJc!#4SMc!#4S@c!#4S;c!#4SJh!#4Sbc!{N?b!{N4b!{N6d!{N?c!{N4c!{N6d!{N<c!{N4d!{2/c!{N1!sB4!{NWe!t`&!sk+!{N3c!{N+c!{N+c!{N+cO!%?08!t%$!vI?d!vI4d!vI6e!vI<d!vI4e!v,/d!vI1!sB4!vIWf!t`&!sk+!vI3d!vI+d!vI+d!vI+dO!%?`Pp+02j!~o&h!~o9g!~oai!~o+g!~oKg!~oNg!~oAg!~o<g!~oKl!~ocg!za?f!za4f!za6h!za<g!za4h!zE/g!za1!sB4!zaWi!t`&!sk+!za3g!za+g!za+g!za+gO!%@S6!t#$!u\<h!u\4i!u@/h!u\1!sB4!u\Wj!t`&!sk+!u\3h!u\+h!u\+h!u\+hO!%@zQ2n!}=&l!}=9k!}=am!}=+k!}=Kk!}=Nk!}=Ak!}=<k!}=J30!#VUZ!yt'k!yt<j!yt4l!yX/k!yt1!sB4!ytWm!xX%!sk,!yt3k!yt+k!yt+k!yt+kO!%@}72m!tj/l!u-1!sB4!u-Wn!sp$!sk-!u-3l!u-+l!u-+l!u-+lO!%@}O32!{z%30!{z9o!{z`!$1Y$!{z$o!{zKo!{zNo!{zAo!{z<o!{zK4!{z[!yF'o!y&/n!yF030!sB/o!yFY31!x+%!sk,!yF3o!yF+o!yF+o!yF+oO!%@}231!te-30!teZ2!sp$!sk-!te230!te'!s0%@!s0'!sX,!%@}K36!{'&4!{'833!{'a5!{''33!{'J33!{'M!sR&!{';!sq/!{'133!{'K8!{'[5!uk&!x},2!x}Z!sp$4!uh-!x}33!x}+3!x}+3!x}+3O!%@}Y36!tL$!sm&4!tG64!tG+4!tG+4!tG+4!$yoL3:!zD&8!zD97!zDa9!zD+7!zDK7!zDN7!zDA7!zD<7!zDK<!zD[!x_Q8!tc$!uL&6!%@}%!%9}$38O!%9}/!s6&!%%yK!u|$!so$9!sd%!vy%s!s3$!${Y<3:!%@fM!tb$!zN%8!zN+8!zN+8!zNN>!zN&<!zN9;!zNa=!zN+;!zNK;!zNN;!zNA;!zN<;!zNK@!zNW!sT%!%@f&3:!yg2;!ygR:!yg'<!sd%!yg-;!yg>=!%@fK3<!t`R;!t`'=!sd%!t`-<!t`>>!%@fK!t`$!{G%<!{G+<!{G+<!{GNB!{G&@!{G9?!{GaA!{G+?!{GK?!{GN?!{GA?!{G<?!{GKD!{G_!yX,>!yXR>!yX'!xH$?!yX/?!yX>A!%@fi!vX$!tN$!s}$@!tN/@!tN>B!%@fI3!%jE'3!%jE'3!%jE'3@!z~NF!z~&D!z~9C!z~aE!z~+C!z~KC!z~NC!z~AC!z~<C!z~KH!#7G_!yFLA!yF'Cp+03B!yF/C!yF>E!%@fD3D!sf>F!%;-G3!%h{'3!%h{'3!%h{'3D!z+NJ!z+&H!z+9G!z+aI!z++G!z+KG!z+NG!z+AG!z+<G!z+KL!z+a!x^$F!x^>I!x^IG!x^+G!x^+G!x^+GO1O5g01K5S3y!wfC!$7'=!&II&!s%$31O1S3zO1S3{O1S3|O1S3}g01LDS3~g01LoS40Q3}!sV'}O1S41O1S42O!'Pa$I!'B3$43Q1JO2S44g01MGS45g01MlS46Q1^Q40Q3?Q1mg01NKS47Q3}Q43g01NmS48!sH$3O2S49Q42Q1JQ!s:%!sw%:O<g01OGS4;!$kN13!%l~$2S4<O1!$bL&?Q4!'RN$4;Q3DO1S4=!sA'EO2S4>g01OlS4?Q1NQ1yO2S4@!'QD&NO2S4A!$`6&y!uX&_!$aA$4B!x&%S4C!s/'D!sQ'!s_$Eg01PTS4Fg01Q0S4G!t0%f1O3pB0000i252Ha!yW$5S4HQ4EQ4F!si'z!yi'!y2$5S4IQ!tr&rO2S4JQ!tg,r!tg,sO2S4K!t^'L!s/'M!t&&!tR&r!tR,!tL'N!tL1s!tL3Of1Q48g01QTg01R:!u]'O2Q4AeS4PO1S4QQ4Lf4Q!s3%RQ4CQ2hg01R[S4SO1g01SGS4TQ!s3'gS4UQ1^!s3$TES4V!s3+cS4Wg01UGS4X!s;'V2S4Yg01VQS4ZQ4Zg01W1S4[g01WQS4\!%F\$X<S4]!yW,!s9$_S4_Q!s<%!yY%`O4g01YFS4aO7g01YfQ!t6&Q4[O2S4bg01ZHf0f2Q48Q2`g01[:S4cO2S4dQ1F!s9&Zf0f!ux$cO3dg01\!#3t$_f1O3O4S4ei264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q44f0i297__arith!s<$9i2:7__sat17!s7$:i2;!s7&5!s7$;i2<!s7&4!s7$<!s='=!s=&6!s7$=!se'>5cstr0!s5$>i2?4cstr!s4$?O4O>Q2s!#3Q$g01\eS4f!uL$^g01]BS4gg01]^S4h!s<%O2S4iQ3}g01^>Q1D!#4,$2sp!#420O6S4jg01_JS4k!s`%!yY$_O4S4lO4S4mO3g01_jS4n!sF&4mO3!#6?$1!$DU$!#mi%g01`GS4oQ1<f0O2S4p!{g%4pQ3fO2O2S4qf4f1!'gv%2S4rO2i2@2Hx!{U$@!s+$!t#$4q!#7@/L!#7@0!sQ$!#7@$!#6a_41Q3~Q40Q41Q!#6#-oO1S4s!zS&tQ45Q!#5u0Q47!sY$s!#5W%4sO2!#5h&:O<Q!#5X4J!#5X&u!#5X/u!#5X$=Q4>Q4@Q4DQ4HQ4IQ4JQ4MQ4NQ4OQ!}t$Q!}m'!}[$Q!}c&Q!}^&Q!}Y&Q4W!|?,YQ!}E$Q4[Q!};$!|x&!tz%_Q4`O4Q4aO7Q4bQ4e!{p%!{d%!{['tf!zI%9!z^%!z{%!{//!z|/!zs%!zk6Q!zf'Q4gQ4i!vW$jQ!yr%vO3Q!ym,v!ym1!$q\+!y_/k!y_%wf6f1Q4r!#>#%!yQ/w!yQ0N!yQ:g01a1!yG3HPO4!#7Y$p,1SO2g01b=!sK=!$ti,g01cL!sP83mg01dY!sl9!'gU'1efS4!&Jx$!y&$1mQ!s5+!'g/&PO2S4yO2!t<$fo!sxCh<S4z!sx1!s5'Q!sm+iD!|OSp,2HFO:Q1]!$wR&!'q3,!${D19!#DB%!s$$S4{O2S4|Q4{O!'fD4!s%5;!sc/!sk,}!uD%l!shF!s%$3d!sn7!s$%Q4|!u~&jSQ1D!u{/!#6$3p,2HLO8!#F9$g01kcS4~p,1S!#3-$50Q1_O3g01lC!sqPQ4~!${5,!sq$1!sq'mV!sqL!$~l$u!zN-ng!scJS5!#@6&!${t-53g0206S54!#IZ+V!wI$55Q1_O2g020VS56!u=&!s<%3S57Q1eQ5!%-3$!sD+!si+WO!%8j&S58!sP$8O1!'t<'!sN,X!t9%9!sQ&:Q1~O2f0Q5:g021!s}4Y!s}-;Q1~f0O3i2A2UZ!~x$Af0O1!t<$:O1g021PQ!sM$!#Im$0O!#BV$!sN&i2B1si2C1ei2D1nn200112B00021012C1012DpB212BQ1]Q57!tj$g021j!#yI$3X!$&E:3WO1p+02HO7g0236S5<!sY,!%%,32!w6&=O2S5>Q42!%$K1!%4_2!v{%!%:G%5g0248!t+&Y!t_<X!t_%IO7Q!tZ+Y!tZ1!zR$?Q3{Q59!s}$5D!sO&Z!s}<Y!s}%J!s}/Z!s}1_O2S5@!uL&!'tO1!xA+O2O5!%3@%5!ub$!st+\f0!sb=[!sb'!xD$4f0!#@3,26O!#7_+1S5AO6!s|,[!to,!t'<Z!t''g0270!t]'!v%<[!v%%L!v%/\!x\4:O1S5BO2S5CQ3{!%:B'!u@&5g028=p+03]!#7J'+03\p+036O5!t#,]!%3R1gO1S5DO1S5EO2S5F!uL$w!sb$!s}&9Kp+03^!s}/]p+037!s}/^!%4Q41!'gm$5!#UN%S5HO2S5IQ3{!#UH%]!t/&:\S5J!sn&_Q!sH/^O1Q4~!s3-!#;/$2:Q1J!{D${O1S5KO2S5LO2S5MO2S5Nf0!#BU%5NO2O8Q2CQ4T!'O`$5OQ5O!#V~&?Q5OO1S5Pg02;fS5Q!tR&`Q1MQ5IO1S5RQ3{O4g02<fS5SQ5Of0O2S5TO!'Sf%g02=HS5Uf0!tx/_!tx+!ww%VO2S5WO3O2i2E2bs!z2$E!~p$>E!sZ-5V!#DH5!$[Y$2S5X!#DH-5X!#DH+g02>lS5Y!#9b,ZQ!%9-%_!s7&!s4'50!#P/,000S5\!#E/0?!u,,]!#Qa+5B!#Qa'!uD%!#Y~%S5_!s/'`!#Qa/5B!#Qa35a!#Qa/!sn%b!#Qd/5c!#S2&PO2S5d!#S2,P!tO+4yO2S5e!tF'f!s/'g!#S20P!tO5h!tO04y!#S215i!#G~/5Y!#592jQ3cQ!vi,1!vi3kf2!#SJ$5lQ4Lf5!s3$Q5ff8!s0&_f;!s0%!#Hyh!#5x$mQ4_g02?]S5n!sB-NO2S5oQ10Q1:O1O3S5p!#IG%S5q!#IJ;5^!#IJ&i2F!#Q;$22!s7$Fi2G!s7&!sH%Gi2H!#Q]%8!s7$H!#Ie,!#Iw:Hi2I!s[&!#JT$I!sr'J!t'&1!s7$J!tB'K!s=&3!s7$K!s+$!#Jd&3!#Pn&_Q5W!y6%5W!yo$!|j$@@!|j&`O1p+0!%by$!}l&AZS5rQ5B!}k,`!}7$O2O2!s7,O3Q52Q53g02Bb!#`:b|O1Q3}!#P_%!s7,!#Pd+3O1!#XL$5s!#Pa8!s['!sS+!#_D$!s4%O2S5t!#_v$Q49!#Ps7!%n}%S5uO1S5v!#3T,u!s>%w!#Py%5ZQ!~v25]Q5`Q5aQ5cQ5dQ5gQ5hQ!|?5!vX%m!vi&S5x!t2&!s>+O2Q5b!}7'!wA'o!sV+y!|a3zQ5jQ5kf3!|g&{Q4Lf6!s3&|Q5ff9!s3&}Q5_f<!s3&~!|pk!vz+60Q4_Q4^!#RsB5s!#Rs/K!{4-I!{n-!|-<!sP-G!sb-F!st%i2L!{v&!#[w$L!s+$!#S\'!ys&!#fe$42O1S6!#O@&3Q2dO2S62!yq9!yN'Q61Q2d!yp&2dO2O<Q5vQ!y0cxQ!x8'Q!x1$Q!x&$Q!w{$Q!wtg^Q!#aa'!u+$!wlB62!wl~!st%!wa2O@g02D1!#X2%!~$&g02E8!#_b?63Q4lO4!s]&3}Q!s7&O2g02FK!#C1%!$eN%!s:$mS64!#pM/!$ek&g02GPS65!sZ2O2Q!s:+d!s:&Q2`Q!sl2!%w>&S66!#t[I!%r,%3!%r,4`Q1=f3!+6d62!#Dk,!+/e467!+,f$68!sb=!%Rq-!s/+q!sq3!s{/9!s{&:n010!s#$20!#rp%!#vHZ!%sr'3!%srJ3!%srM!sR%S6;!#vK<!%su;3!%suJ3!%suX1!t;0!'NY&S6<g02GmS6=!#@F$!}^$!y\Hm!y\&!'Kr368!wh&S6>!wkXl!wk+j!wkKj!wkN!%t0$6?!wk=!'L'5f2!vN&@!wfD!'L+W!#RL$!#S6%!wj%gO1Q!#S=-iQ5FQ42f0!#Rz':Q1_f0!#Rc-h!sJ%Q1_!#T''!ss%h!ss%!#Bu&f0O2S6AQ1mf0!#v{$6BO2S6C!t$%p!#SV$_f!$[`%!#Ia%_O2S6DQ4BO2Q54Q6;!#4B$!#[q'!s7%3S6EQ1eQ6EO1S6F!sG0?!sG&G!sG$GO1!z'I4!%x1%3!%x1%!yoZ!%wq'3!%wqJ3!%wqM!sR%S6H!yo=!%wt7_!v2&IO1S6J!ys+S6K!yv84!%wv]!#_^-k!t|%L!tL&Mp+03c!#_S$dQ!~mT43!wh%41!wh,S6N!wkU42!wk'40!wk/S6O!wn>4!%s-$3S6P!wq>f2!sJ%Q!wd8!sj'Q1kQ!wB;5!wB9S6R!~=N6H!~60oQ5?Q3{!~6-D!}1'!sJ+n!sJ%!~60!x7'!%{?$6S!s;$!#ed%f!#iJ$S6TQ1~!tM'S6UfGQ1_f2O6Q1]Q6I!sC$S6V!sy3o!sy%W!s;$eQ6TO1Q!+UT&!sr'Xp+03_Q1_f3O6Q6J!sG+S6Y!sv2!vx%S6Z!#41%!#4#'sO2S6[O2S6\!s}']p+03eQ1_f4!#4&$6DQ4KO2S6^!s|3!#>e%!zc$6T!+[_'!sp'`p+03hQ1_f5O6!uc$!sG&S6ag02HKS6bg02HlS6cg02J4S6d!w5%43g02K:S6e!xb$g02L>S6f!{s$bQ1^p,1S!s0%Q1Q!s9'!zi%!s='!#WF&!s5&!zb$2!s6,!#g3?4!%yl%S6gO1S6hO2S6i!s`'_!s/4u!s\/S6j!sG3!#O4&!tN$5VO2S6kQ2hQ1^!{t%lO3O3S6m!+It+!s$%g02L[S6n!s0$MbS6og02NeS6pO4S6qO3S6rg02OiS6sQ2kg02Q1g02QcS6tQ3wO1S6ug02RkS6v!$5&/!s%b6!u]$!t-$xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO4S7BQ2bQ!yQ$T3S7CQ!u\%!sG%DO1S7EQ5=Q42Q!uu+!s=%FO1S7GO1S7HO4S7I!sm%Q!vc'U;S7JQ7HQ6tQ1_O1O4S7K!sJ&7CQ7EQ1JQ3{!sE/L!si,4cQ7J!sB'!sJ/M!sJ37A!sE$cO1S7NO4S7O!t305B!t3$!x$-!u&%PO1S7QO1S7RO1S7SO4S7T!u9/!t&$S!tI/U!t#,6vQ!vj%VQ5E!v:$!sM,W!tN-VQ5H!tN0!t<%XO1S7YO1S7ZO4S7[!sX'MQ2hQ6c!{6$7\O3S7]O3S7^O3S7_O3S7`O3S7aO3S7bO3S7cO3S7dO3S7eQ4;Q!|v$7f!#@u%!}#$7g!#Yhg4=!}&'7h!#Yh-4=!#Yh84?!sV+i!#Yh17j!#TV@p-0Q1^!#T\2g02UmS7kQ1^f1O2S7l!#Tf&g02VKS7m!#Tk6g02VoS7n!sB:WSS7o!sB7f3O6S7p!#Ui?g02X7S7qQ1^Q13O2S7rg02XZS7s!#U~%3w!#U~'S7tO7S7uQ2vQ4ZO1Q7tO8!#V;:i2M4__x1pB012Mi2N4__p!s4%NS7v!v?&1kf1Q1lf0!t6%2S7wQ1lf1!s5$!#=o,M!s+$NS7xf0Q3v!#a}'+01ZO3S7y!tC$!#WM~!#WM,Q1lg02YAS7zQ6qQ7AO2S7{Q!s4%6uO2O2eQ!#:]+!sJ$BO4eQ6!}O%rQ7IQ7dQ!#r,&43Q!#z5$6iQ6ifJ!#Cw%6i!v@$F!#:BE!$oa$2S7|O1S7}O2S7~f0!#|{%4Q7fQ!|Qb7hQ!{YC!tu$!{Y7ZES8!x[$!{_%!#R^$!#]N%O4S8!#]SHg02ZcS82!so$rQ!zq&!+z7%2S83O3S84g02[FS85Q84!#]sA!zV'O4__x!#Br$OS86!u<&!w<'f0!}_$87Q87O3!zI-OS88f0!wQ6!'>8$2O1S89!$+7-!tD$!z_~!z_04~!yT$!#xU04!tc$:O2S8;O2S8<O2g02[mS8=Q6iQ8<Q3~Q!#Pn'6iO2S8>Q1m!sC%O2S8?O2Q1kQ!s<+!t//1JO2S8@O2S8AO2S8B!t+$\PS8CQ8>Q8?!s+$Bg02]9S8D!s4$>Q48p-0Q8>O2O3Q45!wD'mQ1^f!#Dj$3!s4%!xp%]_S8EQ1m!$@G$O1i2P1y!sM$P!sS%S8F!|T%!#er%6iO2Q8<Q8Ag02^=S8G!t1'!s%/n!t=0!s19!$;e'8!tY%^cS8H!tg+_FS8IQ1n!tg&4O2i2Q1m!sc$Q!s+$DS8JQ1NQ1N!#nO&NO2S8KQ8;Q8@Q!tg82:!tgE!sJ$!tg+Q!tb'Q8IQ2:!t],!tX1L!wx%Q4:Q8:Q1Jg02_jS8M!#ii%!s%%3?Q3?!tD:46!t>&3?f0O!#Mr&3S8N!$B_,OBOBS8OO<O6!#41k!#{?$!y~%P!#{?+8@!#{?'!z=%Q!#=?%8R!s/'S!#{?/8@!#{?38T!#{?/8A!#9x/5S8U!#5W&lQ8RQ5|Q4LQ5}Q5fQ5~Q5_f?!#pe$8V!#>?$!s%+!xH6!#L'$4Sg02`OS8Wg02a;S8X!yd%adS8Y!v|$|O2S8ZQ!s?$Q!s:&1O2S8[!s:02!'yk%2S8\!s9'!sa$]O3S8^!#J_%bMS8_O2S8`!tK%Q8W!sl04!sg$a!t<1}O2S8bQ!sp%cO3Q8_O2!#84&O3O3S8d!#nL'!#86$!s+/!#86%f3Q!#8R-6O2S8ef7!#8U-fO4S8gf2!se0!sU%5O2S8h!sU1i!s51jO4f!tN7!sg%4O2S8kf7!s5&7O2S8lO4!si1m!s5/O4S8n!#:7'!#Bw8!#p{@5mQ7sQ83!#As&8o!#An+!suY4_Q7r!su+p!suC!#D`8Q!#D[99O6S8q!tRA!#<l'!s/&!#<r$1!,:R$2!s6&2fO2S8rO3S8sO3Q7sQ!$&O$!$&D%xO1O3S8t!u>&O7S8u!u@Z!wEF!tq+2VO1!#FG+8v!u};:O6S8wO7S8x!td~!td%gO2S8y!tb+z!tb;;O6S8{O7S8|!yY`!w|%83!tN'!{m$}O3S8~Q85Q8s!tY'90!urz4_Q8}!#Bw&!ud:<O6S91O7S92!tT,!w1\!#D6'S93!v<B4Q4_!zj-<O3S94!ze,95O8S96O8!s$,!#E2@!s+$Oi2R4__x!#HY$Ri2S4__x4!s4$Si2T4__x!#bH$Ti2U4__x6!s4$Ui2V4__x!&M{$V!s+$Ni2W4__p!#<[$Wi2X4__p!t$%Xi2Y4__p!t$%Y!#9uD!#n8$1O2S97!#<$$!s3%8Q1kf9!sE$|f2Q1|f5f6O2S99O!&GG&!#DS'f9O2S9:f;!s:%9:f=!$2[&Q1|f6f7O2S9;Q1|f8!sR%!%%]%!t>%8O2f@!su-Q1|f7f8O2S9!sn$mQ9=!$S%%!#T'-!s+D!#Hr'!s+$R!s+$S!s+$T!s+$U!s+$V!#Pa$!s+$W!s+$X!s+$YS9>f0!tq$!#`[&GO1O1S9?!#dR$9@Q3]Q3gQ3j!$EC,1SQ3FQ3EQ9?!#J45G!#J4'9A!#J4+fDfUp+01_p+01cp+027p+02Gp+04;OB!yc$9i2Z!$-K%!$cU$Z!#Il,!#Jb-!$8`A!sP-!#Jb@Zi2[!t?&!{;%[!s+$!$'%+3O6!$Cu$!$Cm-5PQ!$C`&44Q1MQ1|Q7zQ!#f3$6Q!#f-d3!s6+7~Q!#eUC!,D7$9BQ!#eU:3!#Zy&9C!#eU,9DO3O3S9E!#eU2Q6nO3Q6oQ6pO4S9FQ7EO2S9GQ5=O2O1Q42O4Q!$F/+Q!$F&%7zQ9FQ7HO2O3!#GJ%E!#Us5I!#Us0KQ7c!#Tb~!#Tb+!#3#5!#DH73{O2S9H!s:1zO2!#DE$9I!#DE3S9J!#DCE4!#C'/3O2S9Kf4!#Bc/9Lf2!#C',9Mf!swBkO4!si/S9N!sx3O!#C]B!#C0D!#B[[!#?_<6O6S9PO7S9Q!t&[!#?#;7O6S9RO7S9S!t&'g02c9S9T!#<FT84Q85Q5m!#;`&6S9U!#;WN!#;O$!#;G$!#:u$!#:m$!zJ697Q98!#9d+5O2S9V!#:+$WQ1kQ9V!#8|$X!#9j+4!sL%YQ!$72%c]S9Z!#9$]!#8n%S9[f0!#8E%!#8B/!#['-fAfRp+01`p+024O:S9\!uu$!#bu~!#bu/!$$T&!#bv%HO2!#bs&!#lG%2S9]O3O1!#403K!#400LQ7b!#b}/!#{6%Q1_f4!$#v/!$%m&!#bL+S9^!#bO~!#bO,!$@Z_5m!{,0S9_!$@U<I!$@UHS9`!s/$!x:fS9aQ4~Q1_Q5MO2S9bQ8=!s4%!#`3%6D!$V#&!sF$cO2S9d!s?0!#`'/!sF$eO2S9fO2S9gO2S9hQ8CQ6DQ9c!s+$gQ8DQ6!s%$!#_|$6DO2O3S9i!#`#=8F!y+%!#]j&_O2S9jQ5MQ9fQ!#_S^!#^k'8KQ5LQ9e!#^`_!#^/-5KQ1cQ!#^&M8N!{c$c!uZ'!vj$kO<S9lOBOBS9mO<O6S9n!{]N!#]]$!wX%o!#]]+9eO2Q9g!#]I%9p!s/'q!#]R/9e!#]R39r!#]R/9f!#]R19s!#utD!#uD'9t!#ut/?!#ut9A!sV+u!#ut19v!}p99p!#^h$Q8V!}vG!#O\\!~5-wQ5q!$Ki=!|@%5^O!$Kq0!#H3:!~H+x!s/$!#H6_!s+$!#H'[9GQ1JO2O1Q3{!#ER=!#8H'O3S9y!#EZ=L!#8P0MQ7aQ9j!sy&9]Q9]O3!s[4MO4eS9z!s^-OQ7`f5!#9~&!#uk&7NO2!se6O!tB1TQ7_!#9l/CQ3{Q6jQ6jfF!#uk&j!}:$!td%B!#u:~!#u::!zt3!#}[+!zXA7rQ85!#`O+!#Aa@S9{!u^+f0!u]%1!s>$|f0!#LU+D!#LU$}O!$`]$!#se~!#se2jQ5MO2Q8=!s1%!#sB0jO2S9~Q1m!sN'S:0!#Uz%!s<'9fO2S:1O2Q8CQ9~Q:0!s+$1Q8DQ9~Q9~!#9|%9~!#rzA8F!y9%!#rP&jO2!#9v%!#7?$!y0N9oQ9qQ9rQ!#6,=9tQ!#55I!yBA!#IRQp!ysD!#]S/0!$T<$!#hK':2O7!#_4e!#hM+:3!t_H!$j'':4O7S:5!#JABS:!#='$!#[i&0O2S:7Q6[!yT&7Q1mf!$gh&S:8!#I8-S:9f0Q9?p+04;!#|_/!#7tA!s+$!#7q~!#7qD5B!#7qD7S!#VEAT!#6M0UQ7^!#VE~!#VE/!{Ts7p!zo-!#Q]V!#6m$!#>G+::!wU$!#QWDNS:;!$3d'Q:7f1!#cZ&f!$Y]$Q!#P_3!$3f+:<!#aq$9}!#ab$:=Q9}p+048O!$pi$!#Or~!#Or>SO2Q!#Ob9U!yM1WQ7]!#<t/!$W&%Q1_f:!#Ob+9^Q!#Kj'8<O2S:>!#Kj%!$+w'!#KQ'!sF%?O2S:@!s?&8QO2S:A!#KI%:?!s:%Q!#K3H9j!$'Z$Q!$#C$S:B!{Nl8PQ8SQ8TQ!#~+B!#FB`9w!#p:F!#n=,!#F?Be!#F?I!#gL5S:C!s/$!#5L~!#5L5!#5'%VO2S:DQ5E!#dv1!#F'?W!zq1[Q7\fC!tCG:DQ5H!#6iEZ!#6iA[!#GT2!$F1%Q9zg02d:S:E!sB%O2O6!s$7g02d[S:F!s|/!$F~%BQ7eO3O4S:GeQ:Gg02ebS:H!sv$!tT'4Q9F!,rr$!$GX%!s/%!$Gj'!$HM'!$H}'!$IM&!$J8+!s\+!$K8&!$K`+I!tZ,!$HZ'O3O3S:I!#j2+S:J!s/'Kf0O4Q!uD+4Q9FQ:KO4S:LeQ:Lg02g0S:M!w1$=!$Yt%!-64'J!$m0$:NO2S:OQ!-8Z-k!sX9N!sX&PO2S:QQ1RO3S:R!sU52!sG$S!,{_$:T!sG6RO2S:U!,{W2:V!sQ6!tm$W!$];+!'K<$3S:XQ4FO2S:YO2S:ZO2S:[O!u}$2Q:MQ:RQ:[p+041!s4$TQ:Zp+040!s4$VQ:Y!$[|$:MQ!so$!$[f$1KO4!s$'!tY,!v;$!#pd+7!#pde4!$WlJ!'Mz%S:\O1S:]O2S:!tH&Q!#q==!s\$S:!sG4!#VB'4!#VB&:`!#q=,:a!ym%b!#q=@:cQ7VO2!yA1:Q!vC&:cQ6vQ7?O1S:d!sL4S!sL,7E!sD4U!sD-A!sD4W!t01FO1S:e!sL&4F!$an+S:feQ:feg02gKS:gQ:c!yb&bQ4h!$7Q$hSS:hO2S:iQ!%ZW$:hQ1JQ7VO4Q2bQ!s=0NQ:d!s=6TQ7E!s=6XQ7A!s=6[Q:eO4Q2hQ:iO!,~c-:jO3S:keQ:kQ:MQ1kQ3[Q1m!%>m1!s%~!s%N4}!zM$!s$<S:lO1S:m!sLA!s$CS:nO1S:oO2S:pO2S:q!xs$!$$<'QO2S:rQ1mQ1QQ!sM%sO2S:t!sM&3vQ!'gM+!%3:$:uO2S:v!sG'c!sc$!}O'!si%wO2S:x!t81!}b$5!}7%y!sZ$!s8'Q1IQ!uc%zO2S:{O2S:|!sc1!~7A!'Xk%S:}O1S:~O2S;0O2S;1Q1mQ;0!xi&:!$hf$;2O2S;3O2S;4!t31u!su/S;5O2S;6!si$5Q!ti$;7O2S;8!s\0!~e+5!~e';9O2S;:!s_$9!uR$mO1S;;O2S;<O2S;=!#6k$;>O2S;?O2S;@O2S;AO2S;BO2S;CO2Q:MQ3[Q:pQ4;Q!uN$;!%mQ&!uW%E!$[Uh@!u++F!#d_/@!#d_9B!sV+GO2S;H!#db/;I!#Mz~!#Mz4:3Q7pO7S;J!#M}':3!#M7I;K!#M7+6Af1O2S;LQ97!#M#5;Mf0Q!%L\%+027O3S;N!sy$!#Lx~!#Lx-;DQ!x_b;FQ!wd~!wd8!$_]A!$B$+!$_K%\O2O3S;OQ7sQ!$AR'S;PO7S;!$#6+!#ZPE!sv%:oO2S;R!sn+S!y/KT!$_~0Q1|f0Q!']q+;UO2S;V!#Zc$!t3%W!yK7Xf0Q3[!yK0Y!t=$!%8W~!%8W/Q:MQ:tQ;C!s/$rQ:s!y_~!y_~!xa@!%ma%{O2!#`k/!#Ys0!#aMDg02i[!zN01P!zN%Z!#Qv&!yUJ[!#3^+1lQ4{f0O2f!%gN&_Q1Of1!%Q'$;\!$f]7;]f0Q3Y!%=;$+02;!#Yl~!#Yl5!#3r~!#3r~!#3r?7r!#3\/!y1K;ZQ4_Q!#3K'!xqK^p!$lH2!$Dc&mQ;\Q:o!xg9_!'ru$4{!xj$O2S;`!xt~!xt@!#3C%vQ;BQ:MQ3vQ:u!y0~!y0-Q;KQ!#<_$x!$oH-]!{l~!{l~!{l{u!#;VO^!z~Ra!tg&7w!#;+$43!zo9b!$t73]!ze~!ze=xQ;A!ze$cQ:w!ze~!ze8!$;S,+01cO3S;c!tl$!#DK~!#DK~!#DK~!#DK[eO2!$_/$!$^t-;d!{m+!#CeLe!#Ce7e!$U0'S;fQ!#CX8gf0Q3c!x]5!&6C%!wg-!{Y~!{Y&|Q;@!s/$yQ:{!{Y~!{Y7!#Tj'GO!-j1$!s5,p+04=!#@?~!#@?~!#@?~!#@?5!$$^/!#LELz!$fA'!{XKi!{X/!$#m$mf1!sp$!{M7j!+3d+!xE'!xQ~!xQG!{Z%;4Q;?!s/$1Q;3!xe~!xe1!v['!s%'!$U+,!$SM~!$SM+!$RkD!$R1+Q93!$Q>~Q9WQ9X!y4&9YO2S;k!$#-1!$#:6!$Pa<;l!$Pa8!$aX/A!$aX$!$aS$O!yZ%!#3c~!#3c~!#3c:!${oFQ8`Q!$\L+;m!$\L+!$wLC!$sfD!$rJD!$q0D!$pBD!$o6,!#>=@4!#5H+;2!$tc+;nO8S;o!{J`T!s+$U!s+$V!{\0B012X!s+$!$mSFkf7!#>~'1|f3f4O2S;p!$m957O2S;qf9!s:%;q!$mC$!$CF$YQ9;!$m#-6O2f>!$lh%9!ur$!|o>!|uC!$lZH;rf0Q!$l@D!}J/!$kx<@!wH$!#8g~!#8g48Q;>!s/$6Q;!tZ$1!#AH~!#AH-iQ!#;u$mQ1_Q9?O2!$<j'!#;g~!#;g:=Q4F!s/$:Q;<!#DC~!#DC8!#m;'G!#m;'s!s-$Q;sfW!#DD~!#DD~!#DD~!#DD64!#DDV;;!#DDSt!#Lv/mf0!&,j&1mf1!sw$!#DK6u!#DK';sO2S;v!xJ~!xJ;O4!$,3/!$,9,!#6o%g02j>S;w!$,;%8!$,;e5!s6+;0Q!$+b:;5!s849!$+A,;xO3O3S;y!$+A@;zQ7>O2S;{!#ah%{Q:o!#9G'!#yn&;wQ;zQ7?O2S;|!sO&|!sO>@O2S;!&1y%;}Q43!sO;DO2S;~!sO&~!sx>FO2S<0!sO%<0!#K_$!sO8GO2S<!&+L%<1!#=f$!sO8RO2S<!#dV%<2!sx>YO2S<3!sO&3!{d%2!$-6/!s$%S<4eQ<4eg02kBS<5Q;zQ!$-7$46Q1^O2S<6Q4k!$d5%7>Q:oO4S<7Q2bQ!s@0?!s@&8!s@4@Q43O4S<9!s@4D!sZ&:!s@4FQ:zO4S<;!s@4GQ;2O4S<<!s@4R!sZ&=!s@4YQ;;O4S<>Q2hQ<6O1S<?O3S<@O3S<A!y~/S<BO2S<CeQ<CQ1KQ4FeQ4FeS<Dg02lKS<E!|@&9!|@f6!$6UJ6!$'D%<FO1S<!yC$HQ!|q;!$'''!s\$S<I!sG3!#9{'6!#9{%!}7-<J!u|%K!}7@Q<?O2S<LeQ<LQ:Mg02mTS<M!$=n%8!vA&:!vAf7!vAK7!vA'NO1S<OO2S<P!vAE!s\$S<Q!vA<7!vA6R!vA%S!vA@S<TQ4kg02n\S<UQ2`g02obS<V!%fL%!&UJ%!+|j$<WO3S<XQ2kO4S<YO4S<ZQ1kQ!vq-!su$Q!sp$Q<VQ!%d{$!sk%5!$`n$<[O3S<\!sk&]O4S<^!skEHQ!s^%_Q4cO4S<`O4S<a!$0M$<b!$04$!#3_$5!xb$!+Yj3<WO2!&I=$<dQ4;Q!wG%e!s[&!wP%f!$0Xh!$0$'<g!t,&!s>+!$0X7D!sV+hO2S<i!#J3-S<!$WTz!$09,!$^jE!#fD+`!$_n'!#@-I<k!tr&;L!up&1|f!&LM$!#@$7<l!#kS4e!#EJ~!#EJ5<eQ!x|b<gQ!x%}d!#T&I!#kA0<W!#kA&!$T9+!x1Jm!x1'!%nH$|f!|_-!x17n!#k#4e!#E1~!#E18!$>s,7zQ<T!%:F$<o!z:&!#3%%<o!uB,O2eg030hS<pQ<TQ<XO2eQ2`p-0Q4n!#4@&YO3S<qg031mS<r!#4d/f!sJ0sO4Q!so&sO2!&>%,101eQ<ZeQ:MQ<^Q<b!#4m,FO2S<!$zR$!&]t$<[!#4h'u!zW~!zWh!#3ZY!z]$5EO2!#3bSv!#3b7!sq$!zW8w!$=W/9O3S<!${C$!#3`~!#3`~!#3`qQ!#3`X[O2S<y!#3c1S<z!x5K{!x5'V!#3f+!{],|!x87}!$<D/!x8$~!t%$!#3g~!#3gCVO2S=0!z?&!#3g%=0!uC-=1O2e!~t'\!#3e6]O3S=2Q!#3`:!sE$3!#3`'=3!#3`5^!#3`$a!#\4%!tv+5IO2Q<uO2S=!u4'!#B8$2S=5Q!'3q%331S=6!tK+!&h^%Q4cO3S=7O2!{%~!{%-Q!$J=q;P!$y&g!#4b2HO2S=8O3S=9!{\'=:Q<z!#4pDS=;Q1!&9&&;UO!%UP01!t%&<O2S==Q<|!#4}0S=>f0!{b,!%vN~!%vN4:MQ=5Q=7!xw~!xw/!$nSB!w|@=8Q7sQ<!%b6&!$n7;=5!%@dI=?!s/$!vffg0341S=@!|x,IQ3{!#=x~!#=xp=:!#8+I=A!#=;+==!#7r5=BQ!#<t~!#<t~!#<t~!#<tI=9!$Kn&cO2S=CO3S=D!#I\V=E!#<t1Q=<!s{$!#I]:=FQ!#<b~!#<b4Q3~g035@S=G!%x4&!%Z+$=H!u$$!/j,&!v#$I!&hD+=GQ3!&3o$35Z!s`+!sU'5t!%FQ%9kO<S=J!#5-~!#5-j60Q7sQ=C!#5-C!%NlJ=!sA%!#AOi!'@}&5I!'@v-1|Q5IQ5KO2S=LO2O2S=Mp+03?f1g036<!s[-oQ1<f1O2S=NO2S=OQ1mQ=NQ=LO2S=P!#;s$!s<+!s~%1c!#gQ%=QQ8CQ=OQ=P!sJ4!%&a,cO1S=RO2S=SO2Q8EQ=OO1!%'7@=NQ=!&-0&=NO2Q=LQ=S!%OA9|!%OAE|!sS&!&-,41|!&-,8!v`$I!',C&IO2Q5KQ=RQ9lOBO<O6f0O4S=TQ=Q!&w344:!#b\%=UO!''^,=UO1S=V!'I''!#^=aE!#bj&1!#^:,E!#^:&;v!#]u-!#D2D!#6?5!&;&,!#D5P!#>h@9Q!&$0-!#6xA3Q4_Q=DO!$VD3!tIW!$W:%!tIO;O!tI+!$/cH!zT'!#E:$|f0!#E7%W!$]$$mf1Q1|Q=W!|U+!sQ%f1f!#y@%2!#Em$3\!sE%!$-24f0!}m&DO2p,1SfB!#[8HS=X!s/$!#4%ei2\3Hx!#5G$\!|F&!'M\%O8!#yR2!#NY%!u}%YO2Q=1!#3^%!#Ly%Q!#Lt,1MQ=YO1g036cQ1OQ<[!%0I%S=Z!#M3%O2O2e!#Nu1<_O4!#OH4`O3S=[!#OH;!sE$\!#OH+\!#OH5ae!#|$'g037CS=]!ss/!#uq$!sv$O2S=^Q<YQ2bQ=^Q<]!s/'`Q2hQ=^!${}$S=_O3S=`O4S=aeQ=ag038LS=bp,2fxQ22g039XS=cQ7FQ2bQ2`Q2k!s/34c!s/3!sA0hQ!+d>$!t>%d!s/'eQ2bQ1?Q:hO1Q5SQ:hQ7!wZ$f!s?5!%f9+=g!s]6SO2S=h!s?/!sM8Z!#p7%!s<%O1O3S=i!t[%j!s,%kQ:jQ<BQ=`p+04;Q!#rz^8!#rzJ8!#7D&lO1S=mO2S=nQ!#rzC!0F`$=oQ!#rz:8!#rz4=p!u]%q!#rz2S=rQ6n!#r{$Q2!-b2%49Q2Ig03:bS=sQ6tQ67O1S=tQ2b!wZ$v!+pw%!s4+!/6s'=u!s<&:d!sE,3zO1S=v!s7-{O1S=w!s7-|O1S=x!s7-}O1S=y!s7,4!t+$z!s7&7V!s/'E!s/4A!s/%g03;kQ5B!xk$S={!tf'e!sz'!&\E%!s48vQ6}!s40~!s4+!t-'Q6vQ71!sK/72!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s40=O1Q2h!{c%3!s$AS=|O3S=}!sLC~Q2bg03=3S>0g03>9!&^#+!%1/$hQ>0!z:$>1Q2{Q7YO1S>2Q!$%9$!$'-'!$&u'!$&d'!$&S'!$&B'!$&1'!$%x'<>Q!$&%12|Q;2!%2N$!s=0!#Ip%!sB73!s=:z!s=9{!s=9!tF93}!s=84!tA942!s=86!sT96w!s=9x!s=9y!s=9!u\96!u\96!u\96!u\96~!s=870!s=9!u\97!v2973!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=%<?!}=A!s$GS>!s'$4!s:/!t>$UQ<X!s/'\!s/'_Q2hQ<U!}o%5O3S>6O3S>7Q2h!#?G%<UO2O1S>8Q>5Q!$6P%!s%$:hQ1^O2S>9Q46O2S>:Q:hO2S>;Q4kQ!s4$!s/$9Q4!ua$!sV$!#3<$O4!#hA$7ZO4S>!~M$!s\EEO4Q42O4S>=!&kA,>>!sdFEQ5B!tB+SO4S>?!s\H1J!s\&S>@!tB,!t?I=!t}&Q7HO!#5u$;!w+%A!wl%B!wa$9S>CQ:KQ48Q4hg03??S>DQ4T!%KL$2S>E!t,$!s9+Q!sU$O4S>FO2Q1FQ>Eg03@HS>GQ22Q!#CE$4cQ=eQ=kg03AIS>HQ2G!#@}%!#?w$=rO2Q=`O5Q!%L]&8Q>FO3dQ4dg03BUS>IQ16!'&/$6f1O1Q1!%D=$6f2O1f1f0!%PW'4of3!'zU$o!0AO$O3S>J!#Oc%!sI+!%%M$!s/$0O2!sc&6f3O1!sA$!'#{%S>KQ>J!sB&4O1!t$$!sB&g03C3!'w&%3f0n20!#GX&12!s-%0i2]2b!#J2$]i2^2b!&j^$^!#S^$S>LQ!uM4>KpB112]!s+$^!s+$DS>Mf0Q1<Q2HQ1MQ2GO1S>!#Uk&2GO!$T~&4o!sK%!uO$Q1<Q>NO2O3dO4i2_1!#LI$_S>Of4f!u/'L!',g+1kg03CWS>P!$9\%<!$9\e9!s6,!#E`@!'oI$2S>QO1S>RO2S>!t>+!#E`<!s\$S>TQ!#E`:9!#E`4>U!{U%V!#4V2!$9\0>Wg03D\S>XQ>CO1S>Y!yz%kQ2_!#Nk%!0JU$3E`S>Zg03FhQ:jg03H0O2S>[Q>YO2O2Q2kO3S>\!%L'%1G!z9%S>]!%R9%>!s5%^O3S>_!#RB,0!wX%I3S>`!#N#%:Q>WQ>CO4!'2P4<!#G_%:!'>'$>a!'>B'0!%MD%!uG$J7S>b!uG&cO2O1g03K9S>dQ>W!se$g03L@S>e!sJ&fO3!'Cf%O!'0Y+2!+bM-1kQ!yH+=!yHf:!yH9=VO2S>g!y%E!0aI$>h!y%<:!$:Z&>i!y+/!#NE$>k!y+BlQ!xw0!xF+!x=+?!x=%mO3S>n!x=2Q!x8+;Q>l!x8:=!x8&;!x8&o!x85lQ!x'%Q>dQ>l!sv&!wq9!'9#I?!tC&=!tC&p!'=lY4>!'9#'<!'=lI4<!#Ro$Q!'=l>_!wk%q!s?-!'8z,!sh-!'8z:!%GL$>rO3S>s!w]/O!$Nu1!vW&!'=D1!{N1?!{Nf<!#5pJ!uS%2!#5t$t!{gE!sV$S>u!{g<<!{g+v!{g/w!{g%x!{gBy!{g=>rO3!{X<=Q>y!{X/>p!{>5y!{>/y!s\&!{>3!wP0@!wPf=!wPK=!wP/z!wPE!sV$S>{!wP<!'-N'>|!wP/}!wP%~!wPA?0Q>Yf1!wP5!{Z+B!{Z$?1O3S?2!w_<>Q?0!#499!,{8%4!,{8$S?3!'Pg,!wy%?0!wy-?!uK$>!wy3!#41I!/GF%4!/GF$S?4!#41Z!/G1'4!/G1J4!/G19!#3v:@!#3vDE!wB%5O!'J9T!{C+B!{Cf?!{CK?!{C'S?6O2S?7!{FE!sY$S?8!sG37!#<G-?9!{4$?:!{4@Q>Yf3!{151Gf6!vg%;Q!vj3!{'0A!vQ&C!vQf@!vQK@!~n-?<!vNE!sV$S?=!sG3!~n+!%]g'?>!v`/?!v`%@!~nBA!}|/?4!}b+4!}b'A!}b/A!vU%!}b3!wG57!wG%B!{?&F!s5%C!wS>B!wS&D!wSfA!wSKA!z~,DO2S?E!wVE!sY$S?F!sG39u!wD/G!wD%H!wDBI!#6B9!--$%4!--$$S?J!w^+5!w^'I!w^/I!sS%!w^0!#6@I!#j[&!/Mg$S?K!#6@Z!/MR'4!/MRJ4D!#6@PD!#6@D!/LnZ!z}29!zn%L!s|&H!s5%M!z}>!$hW&G!z}fD!z}989O2S?N!za<9}!s83<h!zR/O!zR%P!zRBQ!~p0K!z8+8!z8'Q!z8/Q!us%!z81!v7/F!v7&H!v7fE!~6KE!~6,RO2S?!#UlE!sY$S?!#Ul<!$+^&S?U!vt/V!vt%W!vtBX!~H:!-4v%4!-4v$S?Y!w6+9!w6'X!w6/X!sS%!w6-!~FJ!/Q&%4!/Q&$S?Z!~F[!/Pm'4!/Pm,S?[!~IAH!~IQH!~IE!/P4Z!zX+H!zX&J!zXfG!zX99AO2S?\!z<<9?!s83;s!ys/]!ys%^!ys@!}f0Z!yV+<Q!&,N-K!u[fH!}5K!+gZ&?_O1S?`O2S?a!uz<!}8+!s\$!sD3!}5+H!#_{3!v:%!&,EA?c!|L/c!{h%!|L0!|73!-:l%4!-:l$S?d!vp+=Q1M!$#;$?eg03MCS?f!sP%5Rg03NEQ3!/sr,S?gO3S?!,\C$O3S?i!&b{+!wr%!t$2!wr+L!wrfI!wrKI!#Ef-j!wlE!sV$S?k!wo<I!#5~'l!{1/!'b{3!wr6nQ=t!wr+n!vy%>1!wr>M!wr&K!wr&!#^5+>Q?eQ!we%KQ5RQ!wS%p!sp&!#3;$ef0O1Q?iQ>LQ!#jL&68Q?e!&VT&7!#jD168!#jD'?e!#jD%!#j?%?q!#>|&H!sP$7!1I%&<!sm$dO3Q?eO3S?rQ6=Q1=Q?eQ1=!uH5!/Z3%4!/Z3$S?s!uH+@f0!uG&M!uG,!0:#$O3i2`1b!yt$`!'}V%O6!t'5N!t'&L!t'&u!t'+?!uo$!t+$L!t+,v!vM'!vd$!#8vQN!ty$!sx$O<g03OBS?w!+]GW!v6$!sy-!{e'5If0!$D+5M!#4+&x!$D+-?xO1S?y!$D+jX!$D+6!+Io$!${@4Z!sS&O!%FY/!$aO_!$CjB85Q!$`9'!$An@!}|$!{K$=WQ=WO!&bS%!$_^$!&bBHS?z!s/$!$MlfA!y~SO!zv&N!zv,{!#@/%!-E{,S?|O<S?}g03PXS?~!#AiF!/\h%4!/\h%!#AfY!/\P'4!/\PJ4P!#AcP!sU$S@0!#Af@!/[oUfBQ?~!v?>R!v?&P!#3V$@1!#3V'C!+2b,@2!vVXQ!vV+O!vV/S@!v6%!1GO9CO5S@!&Ge,1GfC!&I=$@5!w#,O!vP%6!tg&!sP-!1G9'@7!sA3!1G'5@8!sK3TO2S@9Q!#n=+@:!sI3XO2S@;!x,,!t[&!'@t%6J!sS,DQ2ZO2S@=Q2]O3S@>!x'%S@?!xQ01Gf!#ap$@@!xZ&T!s5%A!x]I!|O&O!|O+@BQ:M!x]5Q!x]&O!xF&C!x]+BQ68Q@B!#=>&!x[UP!sd$!x\$N!}k-@DO<S@E!x_?BO5S@F!w&0B!x_&G!x_,N!w&%HO3S@I!sS3PO2S@J!xe&K!sD3RO2S@L!xh4M!sN3!xh$N!xh/O!sI3!xh$P!xh,!td&QO3S@R!xk3C!xk&S!xk&T!xk'U!xk3D!x\%V!xk&S!s5%W!xk1S@!tL$YO2S@!s~$[O2S@\O2S@]O2S@^O2S@_O2f2Q:MQ@EQ@_f0!s1$FQ@^Q!&Tv,fBQ:!v~$`!&Te,S@a!ud2:!vu$b!&TW$@c!v&3eO2S@d!w;&e!sA0gO2S@f!w84!s=$!y+$i!#Az%!uf%Q!t]$!s6$FQ1=f0!te-!#AI$S@jp+04LQ@`f:Q:NQ48!$&i$Q:NQ2i!{r%S@kO6!ug$cQ@h!t03P!t02R!t&,lp+04KQ@bf:Q:P!t&-P!t&-m!t&&eQ@gg03Q2S@nQ1=Q@d!#Iq/Q!#IqeN!#IqJN!#A_%@oO1S@pO2!#ItDN!#Nb?N!#Iq&@q!#Ne0!#In@@rg03QPS@sQ=~!y0$O2O1Q1Vf>Q2eO1S@tQ48!wE$!t'$uO6Q@e!wh'V!w^0V!w^,vQ@u!|W&eO2f0O6S@wi2a1ApB212aQ!wH&f!wH&@rQ!tP&g!tP'!z@-f>Q2gO1S@x!tZ'!z]/2S@yO6Q@g!td'!sC-!zX3!{:,!tx'zQ@y!tx&g!tx'{!ts%!%UB%@Fe!yU$IQ@]!zY22!{c2@6!t#'p+04HQ@Gf:Q2!{Z-2!{Z/|!zV&KQ@\!t#3PO2Q@vp+04JQ@Jf:Q2!{D-2!{D/}!sl&MQ@[!sl3RO2Q@zp+04IQ@Lf:Q2R!sl-R!sl-~!sl&OQ@Z!wc'N!wc4T!wc+Q1_!w^%TO1SA0!w^+!$Y2&A1O6Q@O!wY+!$RK$!wT0!#7R%!vN%QA1Q@9!wE$A!%#Q$a!t^$RQ@Y!t^&1GfB!&bo%2W!1qL+2W!#OI$2_eSA3O2SA4!u-3A3!u-,!+ce$@qO2SA5O1SA6f>QA3O1SA7!u<&A6O2O!+G[$=QA4QA6O3!u?,!+dN04O!#J~'SA8!uY1@!'/S&`!&q|%!sX,!#In%=Q1Mf0O1!sQ,4!tR&@<O2QA8f^O6Q@;f0O6!v3-UQ@XQ6Jg03RTSA9Q@T!#NI5O!#3h%A:!#NI-A:O1!#NFjZ!#NF6Z!#NF9\!#NF=p-0Q!$tYB!%rB:!&zH89_O6!$jN+!'M{82!&z>CNp-0Q6I!&yv'f!,Ke-Nf0Q9Zf>O!%/@%i2b!'Y|$7!si%bSA;i2c!s:&!+ly$ci2d!s7&!#O=$di2e!s7%8!$gy$ei2f!s7&!#Oe$fi2g!s7&!t7%gi2h!s7&!$ir$hi2i!s7&!#X`$ii2j!s7&!'\p$ji2k!s7&!u[%ki2l!s7&!t{%l!s+$!#On&2i2m2Hc!uz$m!#A$$f<f1g03S3SA<f1Q2iQ2jQ4df0O5O2i2n2Hr!sU$n!s+$0SA=!%db2!s$%i2o4HDI!uR%oi2p4HDI!uq%pi2q3Hms!s3$q!s+$_i2r4__r!&:B$!t0%qi2s4Hinv!s4$s!$tq$n211100001012!s/$0!#a#$_i2t3Hf!sa%t!sSEu2H!%we$u!sRC!s+$!,B0%n20!sL-123!sL$212Ci2v4Hsok!s4$vi2w3Hfb!s3$wi2x3Hv!s3%xi2y5Hpin!ut%yi2z4Hsc!vE%zi2{4Hsc!sy%{i2|4Hai!xZ%|i2}3Hai!s3$}i2~4HIN!sO%~i305UINP!sl$30i312C!zF$31Q6Hf1O6i322Ef!s9$2i332HzpB0133!,1l&6MO1Q54!#A0'1cO2SA>Q56Q1dQ1fO2SA?!s4+!#ot8!+Q=$!+PN-!+P4?Q6ZO1O3Q!+O:Bf0Q1d!&x`&!&wL&0!#CQ%2!#CQd3o!#CQI!+Nm$O2SA@O1SAAO2SA!'cM&6W!si,!,/75!s`+C!#Cr1!+Oi%AD!#Cu25y!#fV,AE!#CfDAFO3SAGQ!+GV&!&ya,!+FU7vQ7PO1SAHO4SA!+GC/Q7JQA!+G>-AJ!sg1_!+H<%7QO1SAKO4SAL!sg4K!sg/MQ7aO3SANO3SAOO3SAPO3SAQO3SARO3SASQ4;Q!vv%T!#9G%!w#%U!#:`h!$J9'AV!#:c/:!#:c0>v!#:T0SAW!#awA7vQ!+@H5!%ti~!%ti5SAXQ1lQ7zQAF!+@C$AY!s4&!+@C30!sJ$!+@C,AGQ7IQAR!'3`+0!+@C%ABQABfG!#@b%AB!#@[&!#LbC!/Ot%SAZO1SA[O2SA\!'\u,A]QATQ!xIbAVQ!wcD86Q88f0Q?D!t},O!%Ev~!%Ev3SA^Q4~QAB!'6h$A_Q8=!s4%!'He/ABO2SA`Q1m!sQ,aO2SAbQ1kQ!s?,!xI$cO2SAdQ8CQA`QAa!s+$cQ8D!s/$`!'Hk%A`!'HkD!xN$!#q=%AB!+<=&!'7a&Ae!wll!'7aQ!&5<D!+4G9!'n'&2Q8m!+3<-gf7Q8jO4O4SAf!&AS~!&AS&!'At:!+1<P8!+G3&5GO2SAgO3SAh!&P~4Ai!t]Z!%PqE!+2W%3!&;2+AjQ8wO7SAk!tD~!tD$11Q1SO!+2:,AlQ8{O7SAm!tIC!w+F!+0;+4O2SAnO3SAoQ85QAh!t>+p!uYz4_QAn!#s>&91O7SAq!t9+95O8SAr!+-LR!s+$!&?7SSAsQ9>f0Q:=!&<W@}!'p^0D!'p^$\!'pc+p+02Dp+048OBSA!,fV$!#6c$!+%M~B!'@|\!#X'$!+%B,3!#aMe0!s6+A!$3W&6ZQ!#DI=!#;r+!$Zu'u!s@/SAvQ!#DI1!#Sp'0!#@c'w!#D[-x!#D[Ey!%n=$Az!+%]DAy!+%]>!#?5$I!#?50KQAQ!#=y~!#=y+!&Rh@!#8j89N!#8j,9L!+#k1A{!#8o~!#8oAAjQ9PO7SA|!sg[lQ9RO7SA}!#3V+!'~BgSA~Q!'|X:!#B=-fAfOp+01]p+021O:SB!,8v~!,8v3!'Sd/AF!'|X'A!'k6,SB1!'St1!{'%K!{'0AIQAP!#G:/?Q3{Q6WQ6W!'ij+!+wa$!t?$6Z!'ij,!#F^~!#F^+9{Q!'hD$!+wQ&!$RV$B2!'hD~!'hD9W!'hD+W!'hD3WO2SB3Q1m!sN'SB4!$KI$!s<+9fO2SB5!'hD$B3QB4!s+$5Q8D!s/$3!#FW%B3!#FWD!wk$!$8n&W!'hD2!wbM!'hDF!#Pq'!$kC'B6!#Pq/<!#dV9>!sV+7!#Q'1B8!xf9!'i<}:3!&fw0!'g6EB9!v}$\Q!'fj1B:!zP/!&5~$B;p+04!%m20!'fy~!'fyASB<!#>XFAz!'woDAyQA!#;dAA!#;d0AJQAOf3!#4X2AHO2Q!#4H8AJ!sg1LQAN!'`}&!#?k&1^!uH?2Q1Mf1!#=}<!#@%81!#@%%B=!uU/!#58$SB>!#5s-!tV+42QACQACfD!#V5&C!#5y+Au!#U\,B?!#U\~!#U\5!uN+!#5|%@!/mX-!y7$!#Uk~!#Uk-BAQ4~QAC!#U@$BBQ8=!s4%!#Uk0CO2SBCQ1m!sQ,DO2SBEQ1kQ!s?,AO2SBFO2SBGQ8CQBCQBD!s+$FQ8!s/%C!#6:&C!#UkECQAC!#Uk&C!#Uk2BH!#Uk~!#UkDQ!#Cp-!+FO2ZQ8^!+F-4BI!#5u'!&p$D:3!#BWB!&o^O!#QUW4Q4_!#U7+!#EBCo!#PH/O8SBJ!#CueBK!w766A!z\+f4O2SBLf5O2SBM!zO$Lf7O2SBNQ1mQ;!/}-$Q9V!{6,!+Vf$mQ99!+UQJ!%`]'!s+$!&q`6BO!#Ei8!~J+!#9v%P!~J,fe!#Qk/45p+046O;SBQ!v>$!#Qk~!#QkH5@Q5AO6!#:AJ_!#O#DAK!#:AAL!#9X0MQ7a!#7Dp!#`_>!}~3bQ!+Q-'SBR!sE&BR!~2,O3!#a5B!s<66Q8eO4f6!#OT-f1!+Qt?8h!sU23!s4/!#3RB!%k,@!#]y'!,$t$BSQ85!%vB+SBT!#3mC!'|iUAn!'|i0BUO6SBV!t9Bg03T>SB!t#9BUQ8pO7SBX!#RR\!$'>98O6SBY!#5YD!#Rj<8q!#6?O!t-Q!#cOE!#`t'SBZ!#de$B[!t<Dm!w-;!s_'BTO8SB\!#U8/SB]!#ah-!#aje!#ad0!#kV>FQ!,Yo$cO3SB!s6'4Q!+&p/SB_!,Ld+!-47$Q!&yQ$2O!%r?'!+ga%SB`!&z4&B`!&z4$l!&y{%SBaQ!+h^$>!$a,&f:!st$SBb!s6,c!$G}&!#5c%9<Q!++N8!s+M!#:&<!&zm-!&zg/f!&w%$!#Ly&!%8C$Bc!+,V$Bd!#:V6B!/P^'!#:a+!s^&e!#:a,>fAfVp+01Yp+01mp+03op+042p+044O!$Ar$!#:g$!$,M$!$/~$d!s+$!y'%!-Mq$g!s+$!'>%$!$,1$j!s+$!$-E$!$2K/!#Kw3K!#Kw<M!#aF0OQ7`f!wR'!#z9'!+Di3!#Y}$O!sb1!+Di00!+Di%ADQADfC!#K&&D!zF+QAv!#Y}~!#Y}??F!#Yn~!#Yn8AD!#Yn'!s1$!#J`0DO2SBfQ1m!sN'SBg!|g&!s<'!#Yn$h!#Yn%fQBg!s+$hQ8D!s/$f!#JZ&f!#JZEDQAD!#JZ&D!#Yn~OQB6Q!#XvI:6Q!+>~$!+7U%!#W'~!#W'Oi!#ChI!+?%CAy!+?%>!|e%T!|e1UQ7^!|,~!|,/:;Q!+<'&?F!'H$$?Fp+045!$/L~!$/L5Bj!#gE3S!#4r;!+<'-AG!+<'20!+<'/7!#Z+&_Q9!vtm!+bRlQ!+=X1:@Q:AQ:B!tyl!+9^~!+9^4!#w`,Ay!&WM$Bk!+9^4!|46!+Y&,!|9>W!xh1[Q7\f@!t_GBk!+9zDAy!+9z>!tO%[!tO1!+9z,!+ZU&B1!zu$!s`4MO4eQ!+:@$AG!+:@:O6O6!+7y+!s_$!+8c'ASO3O4SBleQBlQ!+::11QAy!+::aA!s\'!$>1'!$>\'AIQ!+9{+SB!%#r%SBn!s/'o!+:&01QAyQBoO4SBpeQBpQ!+9}14!$d0$Bq!+9o=4!$d0$Br!$d0$Bs!sG52!sG$t!$d3$Bu!sG6RO2SBv!$d92Bw!sQ6!t_$xQ!$ii'!#e9$3SBy!&xM$BzO2SB{O2SB|O2!+97'BsQB|!+97$:MQBuQB{p+03m!s4$wQBzp+03l!s4$y!+9a%k!'3T/SB}!t\,!v0$!$%-+4!$%-e1!$cUJ!#gz'~O1SC0O2SC!s`'6!$$o&B!%Lv'u!s\/SC!$d&3!#p['1!%3?3SC!$%<5!$%>2C4!+9^5Br!v=&C4Q!+9V4Bt!sD,!+9V4!xu$!sD'AO2SC5!sG2x!t'-eO2SC6!sG$!+9T/C7eQC7eQ:gQC4!ze&jO3SC8eQC8Q:MQ!+4_$!+4>$!+3{$!+3_7!%2P$C9Q!']s'2O!'Xq$SC:O2SC;!s[&!,Tg';!tN$<O2SC=!sw1!#L5&!,n~$C>O2SC?Q1mQC>!sx&@O2SCA!s\1!#mo7!,pG&CBO2SCC!sk$B!+#\$CDO2SCE!sk&!+b2'!t/%FO2SCG!t/06kO2SCH!sM$kQ;;O2SCIO2SCJ!|_%CKO2SCLO2SCMO2SCNO2SCOO2SCPO2SCQO2SCR!+3_-!+h<~!+h<+!'k-'!&qu'4O3SCSpB!#J]~!#J]1!ua~!ua/TQ!++d1!ua$T!tS$!ua~!ua/O4SCU!|F$tQCRQ!++g'!ux~!ux/[Q!+%52!+[{~!+[{6!u_~!u_/^Q;_f0Q!'}x,!u_~!u_7O4SCV!xN$vQCQQ!'}{'!~4~!~47!'}{/Z!xZ~!xZ~!xZCaQ;bQ!,pm~!,pm4O4SCW!xL$xQCPQ!'{b'!xL~!xL7!'750`!#Q|~!#Q|5CX!uf~!uf0eQ!'xk6`O3SC!+=J~!+=J5SCZQ:MQC;QCO!s/$9QC:!xe~!xe7!#Ay'DO!'xn/D!'sC$:!~D~!~D~!~DC!'aA&!#E',DO1!us~!usGO4SC[!xv$=QCNQ:MQ8>QC<!+ui~!+ui/!$JQ=!$Iu~!$Iu+!$IVD!$I7-!'v;gSC\Q;lQ!,F7~!,F75!x@~!x@3!$af>!'tD,!$a7D!$_6D!$^:D!$]9D!$\KD!$[Z,;nO8SC]O!$[V~!$[V$C^Q;r!$[VS!$[R<@SC_!tk$!#3a~!#3a/Q:MQCAQCM!s/$?QC@!#9_~!#9_8B;!#9X$!$Fv&!#9Q~!#9Q~!#9QLB;!ue~!ue@O4SC`!xZ$EQCL!s/$CQCD!#9C~!#9C?!$4|19H!$?|7Ca!$?|~!$?|W!$?0-3O8SCb!#9lfc!$?-8BMQBNQBLQ!+0yaCd!$>?8!$>0>6O:SC!uG%!zb~!zb/p+03c!#4I%GQCKQ:MQ9~QCFp+01n!}g~!}g8!'~U$}O2!,4p~!,4p<O4SCf!v%$J!'IJ%CHQCI!#7L~!#7L8<h!#hB$<hfT!#7I~!#7I~!#7I@tQ;uf0Q<i!uZ~!uZ;!'{V%SCg!%=q2!'%11!'{X'5!#o/e2!s6+!-Z&'C>!s/'BQ!-Y54!#mg1h!'{+$Ci!$Kr$Ci!'ya9Ch!'{+$Cj!sO&j!sO>@O2SCk!sO&k!'{+9Ch!'{+$Cl!sO&l!sx>FO2SCm!sO&m!'z29Ch!'{+$Cn!sO&nQ!'{+8ChQ7PO2SCo!sO&o!sx>QO2SC!';N%Cp!tr>RO2SCq!sO&q!sx>YO2SC!/eb%Cr!'{~<O2O2SCseQCseQ<5QC!xx$!&wY[!&o9+P!'zd$Ct!s@4Q!'{t$CuQ!'zR0O3O3SCvO2SCweQCwQ<DQ!'zF'!,{[z!#qx&!,{I$Cx!s>'!#qZ7!-O_&CyQ!,{;BCz!'yS$C{eQC{Q:M!'tn+5!uI&!,4@p!,3g+!uI'!,3U$C|!uI@!,4X&C}Q!,3GBC~Q!'vt/EQ1_Q<WO3SD0!'wT$D1O4SD!zN$!ud-C~Q<]O4SD3!s?6`O4SD4!#tF$D5O2!$eZ5!'XP$<d!$dU'D6!#cm%!'wP$:\O1SD!+B@$_Q:]O2SD8!#8V_!,W\=!#d$Bb!#d$~!#d$5D9QD7Q!uf~!uf'<mQ!'ql6bO3SD!u3%!#;J~!#;J0!$Zk%SD;!#5N+!$4j$C~!%&c$D<!$Zb$!'e9&D<!'qz/Q<pQC~QD0!'e65D1O3SD=!'<l+!zg$!'<l'!sE%>!'<l$C~QD>!'<l4D2eQ:MQD3QD5!~Y$tQ<u!wn~!wn0vQ!'o'16O3SD!']+$!#Bi~!#Bi-!ua~!ua/{Q!'lT1!ua$!+Jv~!+Jv5SDA!zD7VO2SDB!'lW0DB!'lW,DC!zG,!'lW-!'lI-!z9$!'l;&!s1%!z'53!z'%4!#Io%!'l$$!'Ez45!'kp0DDO2!wn~!wn/=;Q!'h]-6O!'h]~!'h]:DD!udl!'falQ!'f\'5!'f\%!wX~!wX/AQ=BQ!~s~!~s~!~sB=EQ=FQ!~c~!~c6Q3~Q=HQ=IQ=J!y|mK!tmk!'_W$!'_1$<f1Q!'[D$!'cKj!'TLl!s+$!'TE7SDE!#LS/!#6J$5HO2SDFO2QDC!#Lt$!#5L61MQDFO1Q!'T6:!#E^$!'T6,!'T$-!#7#$\!#7#+!'Sr5D4!'Sr+Q!'Sm'!s`$!'SP$D1Q=_O3SDGO4SDHeQDHQ!'S?+Q!'S:@!s//!'Rr&O3SD!+FM$!'Q|&!'Ri5A!v<$J!s?6KO2SDKQ!'R&$O3SDLQ:jQCvQDGp+048!#KX_!+R]6!#KX&!,L]$DM!#KX?!,My&DNQ!+R^4SDO!'Q656Q2IQ=sQ!'Q%9!'Pt4!'Pl'!'Pd'!'P\'!'PT'!'PLNQ!'P?4AHQ!'M+CDPQ>1Q!'LTa!#Sh'CuQ!'C=0O3!'CA'D0Q>6O3SDQQ!'Bh'>;Q!'Ar'!'A='!'@hJ_!'@,&AK!'@`4>@QAHO4Q!'@:$O3SDR!s/$9SDSQBoQ48Q!'@#3!s@$O4SDTO!'@#%Q!'?z1DIQDLQ!'?u'Cv!$Lv%DOO2QDG!'?u/DT!'?u$Q!'<-<!&xH+!+Qzp!+QI+!{]'!+Q7$DUQ!{]?!+R:&DVQ!+Q+ASDWQ>XQDSO1SDX!';-7Q>ZQ>[QDXO2!':r&DY!$MD%!'5R';!&FV$SD!$qw+!&kc27QDWQDS!&eV69!}2&7!&@b$D[!&@b'!',7&DWQ>b!tu&\!&WD&DW!s[%>e!s@&]!':RO!+SRp!+Ry+!wq'!+Rg$D^!wq@!+Sj&D_Q!+R\4SD`!wt2aQ!wl0!wO5!'tw$DbO3SDc!wR<8QDa!wR:!0qX%4!0qX$SDd!wR5aQ!wJ-a!sv&]!'9{S>a!&O4Z;!&K\'9!$Zq'2O<SDeQ!&O7=!'E?$3SDfQ1!/PUD!'E8%Dg!sZ%h!sN-!&O\,!sz+iQ!&O\7>^O!&D/0Dj!#d`2O!%{X7!zi1!'H_p!'H-'Dg!zZ@!'Hh&DkQ!'GZBDl!zW4!'FQ3!z=,:QDl!z=/!'F25Dl!y{/l!s\&!y{3SDm!vF0!'E]p!'EK+!y&'!'E9$Dn!vU@!'{?&DoQ!'E'BDpQDX!'7p,!~-+2mQ>mO3SDq!vc<;QDp!vc0!&eN+!'7J&Dp!vc/p!s\&]!'7JK?3!}X[!24B'4!24B/SDr!}X?!23R%SDs!}X?B!/E7$Dt!}I9!sk+u!}I0!';N0SDv!}>H!'D#y!'CT+!yp'!'CB$Dw!yp@!'D?%SDxQ!'C4BDyQDX!'6W,!yp+?;Q?!v=$z!yp<>!uj&!'BAp!'An'Bc!u[7BeO2SD{Q!'A3BD|!{[/!'@#,!&Cs&D|!{[/|!uG%!{[3!v33!'5:&C!#<,$}O3SD~!v?<?!v?&A!v?f>!s6,!$k`@!52P%!xo$E!#L}3!sD$SE1!yV@!si&SE!$ko'u!se13!s>'!$lY'7!$kx,E!#J03!we5E5!#?>9A!#?>%?!#?>$E6!x#+!'5d&E5!x#-E5!sS%!x#0!#4Z?J!#4ZZ!2=J'4!2=J/SE7!#4Z>!2<Z%SE8!#4Z?2!sK%9!#4Z8!sk+:Q!#>}7!'<[2SE;!#4eG!{B0LQ?5O3SE<!{6<!'=Mx!'<w'B2!zT7B@O2SE=Q!'<NBE>!~O0!'<4+!'4z&E>!yN/>!uG%!yN1!uc/C!uc&E!ucfB!}sKB!}s'SE?O2SE@!s]'i!sG/SEA!vH7!}v+!sK&BO2SE!&>h2!sC'!&>h3;G!}y/!&>hEEF!}y:E!}y&C!}y&G!wQ+!'5=&EF!wQ/F!sS%!wQ-!}w@Y!}w[!2Co'4!2Co/SEH!}w?!2C#%SEIQ!#J,F!'9Q$EJ!sZ%K!~-9!sz+LQ!&rc=!2C^5SEM!~7H!'@9~1^Q!'@#'B;!zG7BPO2SENQ!'?eBEO!yX$SEP!xJ,!yA'!'5$0!'?7p!'>a'EJ!u57!|V+!'?@%SEQQ!'>2BER!{8/Rp+04F!{81!|43I!|4&G!|4&S!uq+=!'/5+G!&rE'ET!sp&SEU!'3b1!sa0!vT/I!vTfF!#4iJF!#4i+VO2SE!&L8'i!sG/SEX!w9@!sK&YO2SE!&/W'u!sC1[!s>'!%+m3F!%vJ&E\!#4{-]!x&3!x-6^!'4=,E^!wB%!'4=?!1+2%4!1+2$SE_!wK+!'4=,H!x-,!2/M$O!'4=/EUQ?qQ!'3,7!'9#,@f0Q!'9Q'!xh$`SEa!'2Y2!'>L,!'2?,I!tO,b!sh'!tf$!#6:QK!ui$!sx$O<SEcQ!'2=]L!sw-!z@'!'2=9!0qE&EdO!&br,EdO1SEe!&bujU!&bu6UO!%}E8W!&bu8!'/{nSEf!weSLQ?p!#:z%!vr+O2SEgO<SEhQ!'/iH!2P]%4!2P]$SEi!#<WZOf0Q?|O<SEj!#<H>M!~,%kO3SEl!#<KG!sX&mO1SEnO3SEo!#<N8!sN&pO3SEq!#<Q>Rf!yt$!'nU1SEs!#<TB!'0<7?sQ!'/fY!3pO'4!3pO,SEtO<SEuQ1kQ!'/M-!'/C-L!u`%vO3SEw!sO$7!s+$!'-j,!'-`%!vb'!sX&xO1SEyO3SEz!sQ-!'-h,!sN&{O3SE|!sz$!'-G0!'->'Q!vb%}!vb3~!vb;Q?vQ!'-1'!'?~,BQ68Q!'?n'!vdVM!sd$!ve$K!ve-F0O<SF1!u:$!',S,!',I-K!uc$F2O3SF!tH$!',1$!'+g-!'+]%!ve'!sX&4O1SF5O3SF6!sQ-!'+e,!sN&7O3SF!w[$!'+A1!'+8'P!ve$F9!ve2F:O2SF;O2SF<O2SF=O2SF>O2SF?O2SF@O2SFA!'+8&F1QFA!'+8'F@!s/$aQ!'&b1N!%G7$FBQ!'&I$IQ@`Q!'&/<N!%GB$FCQ!'%t$HQ@bQ!'%Z/Q!'%U7N!#?deK!#?dJK!#8w%FDO1SFEO2SF!'f4&F4!#?X?!s`+G!#?U2!x%&H!#?U;K!#?U&FI!#?U,FJ!#?UDFKQ@sQDP!'0%$FLO2O1Q1VQ@tQ!'%h&@wpB!'%06!sa,gO2SFM!sa%!'$Q-@xQ!'$o&!'$$8F3QF?!xR22!y%$NQ!&z,,Ev!#?U'FOp+04EQ@GQ!'#l,F>!sk3!y?$P!'#o%GQ@JQ!'#U,F=!sU3RO2SFQ!'#X%FQ@LQ!'#>&F6QF<!'#>2!uq,TO2SFR!uq$F5Q!'#5'F5O2SFSO6QF6!t:&Ey!uI0n!uI'!sX&EyO2!'#-&F!%?r$a!tN$8QF;!tN&!&~^'!tN+A3O2SFU!wA&!&}x%FIO2O1SFVQ!&~W'F!y3$W!&~Z-FVO3SFX!&~];L!yj+YO2SFZO1SF[!u90pO!&~c6LO!&~c4!sQ+!&~c&E{O2QFZf[!&~c'SF\!uk,@UQF:Q6JQ!&~a:L!|:']O1SF^!#Bp+!s7%_O2SF`!#Bsh!#BF&SFa!#Bv/W!#Bv9Y!#Bv7SFbQA!#Bs$!%oae!#:_%mQ!&zK:!sM$o!s+$!1?G$!&z4%!s+$!&z+%!s+$s!&x{Gt!sLH!&yoi!s+$v!s+$!#4$$!,$L$!%=o$!#F\${pB0132!&>%$f!&+Gy!$vF@g03TbSFc!s1%UK!s-&l!&%v&FdQ8[O3Q8]!&+h&Fe!si&!s/9!&+z+O3O3SFf!&,%?4Q9NO4SFgf1Q9M!&+&D!/$f\!&+1+FhO6SF!%,cC!t9W!&,D$!&+6+FjO6SF!&ehZ:3Q9P!&',\jQ9R!&'k^!&+Q]!&'IEBS!vC+!&+~H!s=:Fj!s_+FhO8!slC!&0<9::!s@;!yqF!,0$%aO2SF!xi,nQFh!+xD/!tI=FnO7O8O8SFo!&,Ac!-$+OFQ1^f0Q1c!&,$-FpQ6@!s5-!'Y/$l!&,&%f6!#lF$Baf8!s0+:!s0+<O!&+m&7!&+m$Fr!s6,cO3SF!+CR%Q1]QFr!&-:+7Q1aO3QF!6'i%!s='8!sl&t!s6,aO3O!&@2D!s+5!%%'C!s+$!-$u%f0Q!&+x'3!4ik-!&+{/f>fAp+01S!&+b/!&+]%p+046!-$p/!&+bm]Q1`Q1bO2SFup+03h!+YY$!0^T'\p+!&hW$!62<$!'0v22QC4O3SFv!',n>!',U'!%ma+!%ms'!0L~,!0Kz%AQ7NO4SFw!s@,4cg03VJQ:eQ6tQ1hO1SFxO4SFyQ7`O3SFzO3SF{O3SF|O3SF}O3SF~O3SG0O3SG1O3SG2Q4;QB~O1SG3!#@2%C0O2SG4!#;p_!&$u=!$VE'!'+r8Y!%$a~!%$a51lQC5Q!%iP$!'+d32QC4!'+d/FvQ7IQG1!%|A+2!'+d%C1QC1fI!#Fc%C!#F\'^Q6i!&1Q,G3Q!vy~!vy'!&UR&!#Q/4!1pk$2O1SG5!'+L~!'+L>Q4~QC1Q8<!&1w$!s1$!&1w/C1O2SG6Q1m!sN'SG7!#5Z$!s<,AO2SG8!&1w$G6QG7!s+$8Q8D!s/$6!&1w%G6!&1wD!x&$!&1w%C1!&US1!wyl!/<xR!&zB&1mQE[!&<+$G9!%Eu?E[QEV!&zM/Tp+01^p+01bp+026p+02Fp+04:!/||&!s+$!&zJ~!&zJ]3Q!&%h'Ch!$s|$G:!&waDCh!&wa>!~2%I!~21KQG0!}R~!}R/!&sX=!}I/fAfQp!-=/%23!-GO~!-GO5!&36-C4!&sU'C4!&sU,G;!&3F1!vw%K!vw0AIQF~!#6'/!&sU$_Q6_fH!&sU&!/q/,C>!#6'~!#6'7!&sU3CO1O1SG<!&sU~!&sU9_!&sU+_!&sU3_O2SG=Q1m!sN'SG>!#5l%!s<'9fO2SG?!#5l%=QG>!s+$?Q8D!s/$=!#5l&=!&sUE_Q6!/on&6_!&@e2!wbM!&sUO!&r}'G@!#Y>/>!#Y>0?>!#Y/1GA!xT9!&AK1B9QB:f0QEXp!/YK~!/YKn!#5[&G:!&qMDCh!&qM>!}W$A!#5P0AJQF}f5!~P3AHO2Q!~@9!&qM-FvQALQF|!&qMP4!&qMACy!&q/4!#3J-!t5+42QB=QB=!'$#'B=!#3P,B!#BU~!#BU?!#ks'!#3P%B!#l7+!#BH~!#BH8B=!#BH'!s1$!#3Z/B=O2SGCQ1m!sN'SGD!#3Z%!s<+AO2SGE!#3Z%CQGD!s+$EQ8!s/%!&pu&G!&puE!wu$!#3Z%B=!#BH~!#BHNBKQ!&jp:EY!x&,fg!#B#/47p+048O!wn%!#B#~!#B#H!&j^E!#3R-_!#A|D!&j^=!~i%L!~i1MQF{!|yq!%iWA!%\c1Fc!s+$d!0=#%6xO2SGFO3Q8\!#e5&GG!s[3GF!s^-\O3SGH!sS+IQ!0><742O2!&v|,]O3!sX+J!sX&!t6+!sj+!sAc!s/~!s/~!s/N!ui+G!s/4I!s\d!#jV0!s${!#kS78k!&qQ97Q8lO4SGK!0_N0!&qT95Q8f!&qBR!0@]W}!#eK,h!-W0+6SGL!#f}YFj!#lFF!#f[+GMO7SGN!#mYYBTO6SGO!tzD!&r^BQ!&r:^!#k9G!&qw<w!&qw}BZQ8{!t-E!&px,!#mIP!wA-GL!#mI[Fj!s@;GMQBT!#li/!'Hz&SGP!#lO-O!%y+|!#:5@!#jj$3Q1h!#lg-GQ!#k>+3!&ri%!s3'aO3O2SGR!s8&4!#mJ1GSQFr!s5-TQ1]QFtQ!&sQ$4O!%\P&lQ1_f;O2SGU!#mA$kQGUf>O2QB`!sG,<O2fA!#m_'=!#lq$GV!s6&<!#m_$G!//\%QGW!tG+!sH&>!uO1!sB']QGV!uX,=!#n/$!s3+!%7|%!#?M%1|f<!0^Z$!&tNa!#nLT!-pUAf!&tl0!+}i$GX!%zw$!#ZR6X!#l|%?O!4@9'!#Iw+!se&!#Ds->f?f@fCfXp+01[p+01op+041p!#o;'!#E2,!#D0$!#oEs!#OS1K!#OS<M!#Ch/FwQFzf!6vX,!#jY'!&u+$!sg5Fw!sg1y!&uj%!sg+6!sg&Fx!sg:y!#`80!&uo02!&uo%C2QC2fE!#kD&2!}<+Q6j!#\?~!#\?@u!#Om0Z!#\?~!#\?8C2!#\?'!s1$!#k,02O2SG[Q1m!sN'SG\!#3<%!s<'!#\?$]!#Oc%[QG\!s+$]Q8D!s/$[!#Oc&[!#k,E2QC2!#k,&2!#\?~OQG@Q!#[YI!&u~&E[p+04:!#[Y~!#[Yu!&u{CCh!&u{>!#f2$T!|q1UQ7^!|9~!|9/!&u{,GZ!#6b$GZp+047!#xU~!#xU6!#ih1S!#5i;!&ux-Fv!&ux22!&ux/9!&ux/!vqk!&ux~!&ux%!tyk!&ux~!&ux4!#s61VO2SG^!&uxDCh!&uxC!xh%W!xh1[Q7\fB!}_H^!&uxDCh!&ux>!tO%[!tO1!&ux5G;!zu$!s`4!&ux,Fv!&ux>!&uz-!sa$!$-4%BQG2O3O4SG_eQG_!&uz23QCh!&uzXFy!s/'wQ!&uT&O3SG`!s/'a!&uV03QChQGaO4SGbeQG!-^v$F!$M~+6!$UE$Gc!&uV=6!$U:$Gd!&uV$Ge!sG52!sG$f!&uV$Gg!sG6RO2SGh!&uV2Gi!sQ6!t_$j!$Yv+!3;`%SGk!%vU$GlO2SGmO2SGn!009$1Q:MQGeQGnp+0!00'$GgQGm!&ur'GiQGl!&ur'!so$!&ur$!0098!v,$!y}$z!&rZ5Gd!sD,!&rZ4Gf!sb-!&rZ3!uy$!sD'!0,23!ul%!t$&!0,&7GoeQGo!&rT$z!wc&jO3SGpeQGpQ!&rTL4!#z5$qQ!&WY'4!&rT&GrO2SGs!s[0:^O2SGtQ1mQ:!/?>$SGuO2SGv!sM0C|O2SGwQ1mQC|!st&xO2SGy!sM1}O2SGz!sM$}!&r2$G{O2SG!0$J0:_O2SG}!tC$_!st&~O2SH0!sM1`O2SH1!sM$`!&r=$H2O2SH!vZ%SH4O2SH5O2SH6O2SH7O2SH8O2SH9O2SH:O2SH;!&r=-!%fW~!%fW+;KQ;M!%i&~!%i&~!%i&@;TQ;X!%i&~!%i&5!/w['H;Q!&qr'!ue~!ue/!&qr4!&`x~!&`x6!u_~!u_/!&qr4!&`d~!&`d7!xK$vQH:Q!&qo'!}f~!}f3!&qo3\!xW~!xW~!xWCaQ!/na5\!xZ~!xZ=xQH9Q!&q}'!&2>~!&2>/;eQ;gQ!&2%~!&2%7:MQGsQH8!s/$qQGr!{D~!{D7!#>M'FO!&o$/F!&l3$<!{U~!{U~!{UC!&o$5FO1!us~!usG!x|&vQH7!s/$tQG!#5B~!#5B-C\Q!/b>:!$Fr/A!$Fr$!$'l$!$Am~!$Am5!v$~!v$/!&hz%!$J'P!$J#<!#AJ~!#AJ9GyQH6!s/$wQGx!#3V~!#3V8E!#l~%!$>E&!#3H~!#3H~!#3HLEX!ue~!ue@!x`&|QH5!s/$zQG!&6B~!&6B-CcQ!&dW:!$7~>8!#3=~!#3=4p+03e!vD%H0QH!vM%}QG~p+020!yD~!yD8m!yD$[O2!#jo'!yD~!yD;H3!&A`%H1QH2!~~~!~~;\!%AX$E\fV!~{~!~{~!~{C!&dQ%!~{&\O2SH<!ue~!ue;!/a47O!&dY5C~!&c$$H!1^G%H=!&_i:~!&c$$H!/q-%H>!sO>@O2SH?!sO&?!&c$:~!&c$$H!1vQ%H@!sx>FO2SHA!sO&A!&a4:~!&c$$H!2u5%HB!&c$:~!&c$$HC!sO&C!sx>QO2SHD!sO&D!tr>RO2SHE!sO&E!sx>YO2SHF!sO&F!&c$AHGeQHG!&c$$~QCvO2SHHeQHH!&a[/!/f=&DO!%8p/!&_p$HIeQHIQ!&_p-!&/E$1O4SHJQ!&]2-!s?$<]O4SHK!s?6`O4SHL!#_T%M!&]K4!&]71<FO1SHN!uu&<!wc$O!}<`!$Wx'!1DD'HP!t,&!s>+!%287C!sV+Q!$X21HR!#UfJ!&^/0d!#4q~!#4q5HNQ!v[bHPQ!ucD!&^+9d!#4o~!#4o7!$N6&!|L+!#tp$DW!$i$$HS!&]~0HS!&]~3DW!&]~/!&]p-!{f%!&]b%!s1%!&F\3HJeQ:MQHKQHMQ!&]b'!wL~!wL/!&]b38O3SH!'X5~!'X53!ua~!ua0!&]b3!ua$U!tS$!#;v~!#;v1!y}5VO2SHV!&]_0HV!&]_,HW!z$,!&]_:!z$$!&]_&!s1%!z$5K!z$%L!&]_A7!&]_0HXO2!wk~!wk/!&]_18O!&]_~!&]_:HX!udl!&]_v7!&]_%!wX~!wX/AQ=BQ!~p~!~p~!~pB!&]_$!~`~!~`6!&]_/!y|lK!tmk!&]_->!&]_'4;Q>Q!%iI'>R!%iAjD!%iA6D!#B7&H<!#Au-!&^D~!&^D'!#Gl/!#7+$5HO2SHYO2QHW!#H5$!#6-61MQHY!&^A=!#FT$!&^A9!#7a$\!#7a+!&^A5HL!&^A6!#?E$GO4SHZeQHZ!&^3=DIO3SH[Q!&\y1:QD`!&[658Q2IQDSQGa!&VI:GaO4SH\O!&VI9!t8%!&VI5`!&VI4H\!&VIM;!%`6e!/2-+!/1U+!$P@&!/1C$H]Q!%_l>!/2F&H^Q!/184!%^z0H_!&QSB=f!sq$`O3SHa!$R`,!&4<09QH_!&-@9;!w{&9!%op$Hb!%hr'!&JV&H_!%~-,H_!sS%!&UoED!2Np$!-H?J!4>6%4!4>6$SHc!%qIZ!4=y'4!4=y/SHdQ!%qX=!4=1%SH!&RO$!%qUB!8L/$Hf!sZ%!$8q,!%qR-!sz+hQ!%qO=@!x1%iO3SHj!x1/SHk!#Sr4!vr$!&R8?>!{Kf;!%h[J;!%>R&O2SHl!sZ&Hf!{g@!vZ&mO2SH!|Q+u!sC1!/:n<;!+-v4Hp!|U3!|Y6q!|Y=HiO!-L0<<QHq!|J/Hc!|05q!|0/q!s\%!|04!wk&!&Je$!&QW/!-jc0!tL0=!sV$!&QI,!-fh+!&QI'y!&Hl-!-fh%!&QIM!}:-!4@%%4!4@%$SHr!}:[!4?l'4!4?l/SHs!}:?!4>|%SHt!}:?GX!sK%u!}'9!sk+v!}'?!,yR$Hw!xg1SHx!}$H>PQE5!&Ot<!s}3!x@0@!}]&!-bop!-bA'G!&3;7GYO2SHyQ!-apASHz!{Q0r!z'+!%m-&Hz!{Q/z!uG%!&OqD!-bN~!-bN9!-a{+!#7Z&!-ai$H{!v?7!#4K'!-bf%SH|Q!-a[BH}!&Gm/!-a[+!&N=&H}!vK/}!ub%!&N=K!}N-!4BQ%4!4BQ$SH~!}N[!4B<'4!4B</SI0!}N?!4AL%SI1!}N@<!sK%2!}N9!sk+3!}N9!-\52SI4!}BH!&NW1!~=%G!~=$I!z4?D!z4&F!z4fC!#;u8G5O2SI6!}P'<!}P8BO2SI!}t+!&=_'!#;>&HQ!#;/,I8!zP3!zT5I9!}y0~!zT+!&OC&I9!zT-I9!v&%!&OC3!&E?+!-^%+!&KZ'O!&CH-!%{v%!&KZIE_!zz[!4C2'4!4C2J4!4C2M!2QN%I:!$Qz0!{$/!st-!#9M:!4BmW!&KK-GQE^!x-/!&Ab,!&I]0!-Z<p!-Z&'I:!zc7!#5t'!2T%%Q!-YqASI;!yz/;p+04H!&IZ5!&Bg,=Q?eQ!&BW'SI<!-Ul2!sQ/!v#/!-Z`p!-Z/+!y-'!-Yu/!v38!-Zu%Q!-YjBI=!&G_,I=!{:$!&G_5!&FM,!&GE$!&FN+1!&G5'I<!&G5<!&8u+@f0!&8t+!vm$!-Re3!-Ur,!&G2$!-Ub'!y{$!&9MRp!&F3'O<!&Fw^!-S+,!x/+5If0QF^Q!&&VaFaQFbQ!-NY~!-NYBNQ?tQEtO<SI>!&EG>@1!#6&'!-IT%!#5>0!-Hw&!#52C!---$1SI?!#521!-H+'!#4~3!-GKJ!#4u&!&Cl7@C!&ClZPf0Q@DO<SI@Q!&CZ4@H!v4&!&CHBN!uo'A!uo/@;Q@!7%2%!&C04!-DO2!uo;Q?{Q!&By'Ei!|T+!&By${!~2'1kQ?}Q!&B-4EkO3SI!vJ$!&Aw7EnO3SIC!s:-PQEpO3SIDQ!&AQ7!&Hh3IEO2SIFO2SIGO2SIHO2SIIO2SIJO2SIKO2SIL!&AE&?}QIL!&AE'IKQ!&AE7P!-E%$!&AB$K!&AB@P!-DK$!&A?$J!&A?IP!#7seM!#Bk8?yO2SI!'@'&Em!#7y?!-^j%!sJ'u!s=/SI!-yb3!#WC'M!$'G&IO!#C=-!&`k3!#8k5QQ!&@jOIQQ!&@_WIBQIJ!wo2!-Aa3H!#8|&p!&@&$!&@Y/II!se3!-AG+I!&@V1IH!sR3!-A,+H!&@S-ICQIG!&@S2IQQ!&@H%En!&@H+EnO2O6QI!,$Y$=QIA!u2/I?O!&@E0IA!&@E'!vh&:MQIDQIF!&@B2IQQ!&@72IOO2SIRO1SIS!&@:+IS!-?k0ISO!-?k&A6!vg0<O!&?g6N!&?g5!sQ+!-?L'QO2QA5f]!-?L8IE!&?d/@o!#pq'@p!#pqjY!#pq6Y!$4&9[!&[48!&?9~!&?9~!&?9~!&?9Yi343Hs!xu$3!uc$32i353Ef4pB0135f0O1!4Bw'1021112C11!4Bw'i363Hn!-9=$6!sSE73Hp!ww$37i383C4!ty$38!3kK+f0O6i393Hp!ub$39!&@}$eQ6<O1Q!4GK-g!#67$TQ!3j50!s7%3SIUQ1eQI!&b#%!4FG3hO!4FG'IV!sP$VO!3j>I3!5Ll%3!5Ll36:!-e_&IW!#@1V3!5Lh'3!5LhJ3!5LhE6L!#Q7;3!5L\;3!5L\J4!5L\Z6!ui$a!xO%!3i|V1!wN&!8=+%IWO3SIX!w=U40!w=+!8<x/SIY!w@?!8<9%SIZ!wC3!3ij93n!w3<n!w3K3!w39SI[!w6A!s-$!3j2'LQ1!3j2,m!3j23BQ!3j22l!3j2=!6h;$6UfE!&>4$6Q!3i['6HQ!3i2$]Q!3i2&!3h~&6SQ!3hN$c!%PC$6Q!3hC'6WQ!3gw$fQ!3gw&a!&:221!#Ce%!,~-y1!-`#3!,}Y+w!sZ'!,};$SI\!#BfA]O3SI^!-Bs?!2=z'!%4Z'!2>F'!,'D'!3`i,!3`a+vQ7XO1SI_O4SI`Q!%5?1!&<_'I_!-Bh,Ia!$$|'3SIbO3SIcO3SIdO3SIeO3SIfO3SIgO3SIhO3SIiO3SIjO3SIkQ4;QAZO1SIl!#=E%A[O2SIm!#>^h!#w1&SIn!#>a/;!#>a0>|!#>R0SIo!$5sA!&=58XO3SI!#=p$!$6/~!$6/-!-C%$I]!,$$$Iq!s4&!&=C31!sJ$!&=C,I^Q7IQIj!%Cd+1!-C%&\QA\!&->'A\Q1!%yl'1!%P},IlQ!wmbInQ!w/D!%yl&E?!&=#~!&=#BA\!%y]'!s1$!,Gx0\O2SIrQ1m!sN'SIs!#hr$!s<,!wd$t!%Px$IrQIs!s+$tQ8D!s/$r!%Px%Ir!%PxD!wf$!,Gx&\!%y]2!w]k!-B>~!-B>-9K!-B93!%m^2fO4SIu!-BN+Iv!+ef~!+ef'!+a%~!+a%'!%nl@~!->{0Iw!%g<+6!%g,~!&Tn+!&BD'?T!&BD$Ix!$w???TQ?R!&BD/Sp!-1q%1ap+025p+02Ep+049!&BD~!&BDj2Q1!-=h0!,;`p!,;/'!#>`4!,:x+w!sZ'!,:]$SI!1G}AI!%FH$SI{!&D=DIz!&D=>!#9+$I!#9+0KQIi!#8L~!#8L,!&D==!#8_-fAfP!$~A&22O:SI|!xP$!#<s~!#<s/!%YV,I]!&D@'I]!&D@,I}!%Yf1!vz%K!vz1LQIh!#=$/!36I89^!wGl!%Yfm!33~19dQ9hQ9n!tyN!%d'F!+X3$!3&q~!3&q@!~p'I{!&?YDIz!%YsC!xu%L!xu1MQIg!%XE+I}QI}!%XE/!s[%M!s[1OQIf!3&k'!#D8'!,e$3!sb%O!sb1TQIe!z60!,e$$vQAv!-1++vQ!#D8+2!#D8~!#D87!%n7&ED!,e$~!,e$9v!,e$+v!,e$3vO2SI~Q1m!sN'SJ!3%6%!s<+9fO2SJ1!#D-%~QJ0!s+$1Q8DQI~QI!3%6&I!3%6E!w\$!#D-&v!%n$2!|{w!w_8!%n$9?Tp!-=,~!-=,R!~$J!%n$CIz!%n$>!|b%T!|b1UQId!|&~!|&/!%n$,ED!#C-$J2QEDp+046O!%n'~!%n'@I]!%n'$!#;C9U!vO0I`QIc!#43/!4{?+!&me$!s0'!,rC'!sB-^!#^@-41O1!#4O~!#4O?!tP%BO1!#4V~!#4V8!v-,!#Qe&!s8/!#4d/!s?+O2SJ!,|f$!sc0SJ!-Md%!sC4AO2SJ!-Mk%J3QJ4!s+$5Q8D!s/$!-Mk&J!-MkE!xJ6!#5/%!tm-!#R>~!#R>KQ1!-M0p!&}qB!-=E-SJ6!0w#D!szI!3#J,!-NKCJ7Q1^Q6CQ!36I,!-<S1!sM$8!{Z+E!%N6$!,vMH!#O?~!#O?PI!%mL$SJ9!%vMDIzQI_!#8V@I`!#8V0[QIbfA!tZGJ9!%vHDIz!%vH>!#6V$[!#6V0!#ev'f9!#7D2I_!#7D;Ia!%vT+I^!%vT:!,kA-I]!#gW&BQIkO3O4SJ:eQJ:!%vN22QIz!%vN'Ia!#h52I`Q!3#S'J;!%uw02QIzQJ;O4SJ<eQJ<Q!%uw15!%uw$J=!%uw=5!%uw$J>!%uw$J?!sG52!sG$@!%uw$JA!sG6RO2SJB!%uw2JC!sQ6!t_$D!#rI'!,cq%3SJE!%7%$J!s'$GO2SJH!%uw$0Q:MQJ?QJ!#t@%:MQJAQJGp!%ui&JCQJ!%ui%:MQ!so$!#pf$!%uw8J!$E$0!+|Cy!#Wj4!4W8+w!sZ'!4Vr%JI!#Wj@JJ!%wp5J>!u=&JJ!%wp5J@!sD,!%wp4!wr$!sD'!%wp3!we%!t$&!%wp7JKeQJKeQ:gQJJ!y\&jO3SJLeQJLQ!%wpL!'@&$JMQ!%`I'3!%wp&J!y@$O!s[07~O2SJPQ1mQ7~!%wp$JQO2SJR!sM09BO2SJSQ1mQ9B!st&TO2SJU!tQ1w!tQ-V!#=o+3!2z/&JWO2SJX!t&1CO2SJY!t&$C!%wW$JZO2SJ[!z~&\O2SJ]O2SJ^O2SJ_O2SJ`O2SJaO2SJb!2wJ17|O1SJc!uV'}O2SJd!#=h_!&:n=!%>=4!%72'!-,A~!-,A5QJcQ!u^~!u^+!,jy3!u^~!u^7!%x#'JbQ!%x#'!ur~!ur/!%x#49!xS~!xS~!xSC!%x#49!xT~!xT=vQJaQ!%x#'!us~!us/!%x#7[!xW~!xW~!xWC!%x#7[!xZ~!xZ=xQJ`Q!%x#'!xZ~!xZ7!%Ns0a!x[~!x[~!x[C!,j{8a!x\~!x\<JOQJ_!s/$MQJN!x\~!x\7!#AP'EO!%zs/!#Pn%;!xl~!xl~!xlC!%zs5!1O|$!us~!usD!x|&RQJ^!s/$PQJQ!v/~!v//!%zs=!$#I/A!$#I$!$#D$!%zs~!%zs5!v$~!v$,!$0&D!,hZ,!$/CD!$-W~!$-W+!$-&,!2\t~!2\t&!%~4$!$,sP!$,o<!%~4~!%~49JUQJ]!s/$SQJTp+01o!#4#~!#4#6mQ1_Q?TO2!#q{'!#3q~!#3q:XQJ\!s/$VQJW!#9o~!#9o9!#cP&!-yc$!#c_1!#9o~!#9o~!#9o=!#3[%!#iSk7pQ!#h~/!3#VKJ!3#V/6BO2!3#D8Jf!#;l+w!#;l,!wp~!wpC!zy&[!%a0%JYQJZ!zy~!zy:?U!$cS$?UfU!#AY~!#AY~!#AY@!%}//?UO2SJg!ue~!ue;!%}/9!#^s/!,b`'!4W5~!4W5/!4V~+!#`a'!4V`%Jh!#eCAi!%~~$J!,bW%J!,bW:Ji!%~~$J!,bW%Jk!sO>@O2SJ!,bW%Jl!%~~9Ji!%~~$J!,bW%Jm!sx>FO2SJ!,bW%Jn!%}29Ji!%~~$J!,bW%Jo!%~~9Ji!%~+$J!,bW%Jp!sx>XO2SJ!,bW%Jq!tr>YO2SJ!,bW%J!,bW?SJseQJ!,bU$JiQ!,5Z^!2^&5X!,bD$JtQ<@!xs%u!xo/SJvO2SJweQJ!,bG0!,_|z!zm4!3lV+w!sZ'!3l8%J!+sn@!&%E$JyeQJyQ!&%E-6!&%}1!u9_!2i<Qw!sZ'!2i0%Jz!u9@SJ{Q<YO4SJ|Q!&&}-6QJ{!&'>$J}!s?6`O4SJ~!#k;$K0!#ju$<cQ<d!2tp~!2tp,<kQ<lQ!3BS~!3BS~!3BS>!&%g$Q!3?G~!3?G7!#3D'!$#p$J{!$N8$K1!2SI0K1!&%M3J{!2SD/<q!%ih+!yC%!2R{%!s1%!%ih3J|eQ:MQJ}QK0Q!&%M'!w2~!w2/vQ<wQ!3fW~!3fW~!3fW>!&%=$Q!3b]~!3b]7!y]6VO2SK2!&%,0K2!&%,,K3!y`-!&%,9!y`$!&%,&!s1%!y`5}!y`%~!&%,A6!&%,0K4O2!w[~!w[/!&%,17O!&%,~!&%,:K4!udl!&%,v6!&%,%!wX~!wX/AQ=B!~`~!~`~!~`C!&%,$!~`~!~`6!&%,/!y|lK!tmk!&%,-=!&%,-=l!%7:'=m!%7:jC!%7:6C!$wW&Jg!%6{/!&%,~!&%,:K2!&%,$K5O2QK!%\<%!#6-61MQK5!&%,=!#=~$!&%,9!#7a$\!#7a+!&%,5J~!&%,6!s`%`O4SK6eQK6!,`:L!24N=2kQ!24N0K7!s/'!,_V$!,`X7!23d0!24$0!,`[$I_O2Q!23c%K!1N{$K:Q:jQJv!23c%9Q!#I~^!,W~6!#I~3!3&:+w!sZ'!3%w%K;!#I~2SK<!&+@57!,`P%6tQ69O1SK=Q!,`X66tQ2\O1SK>Q!,``~!,``8!21k0I_Q=|O3SK!1|bASK@!,`se!#R?'JtQ>!s~&!-5S/Q>7!,`h8!,_{+=QI_O4SKBQ!1y3'KCQJ;!&0R7!s@$O4SKDO!&0R9K8QK:!&0R+J!&0R&K<!1xl4KD!&0RM!,[&z!zu5!sw&!zu&7O1Q!3-S%K!-7DAKFQ>XQKCO1SKG!,_h>KGO2!,_h&KHQ!,Z}?KFQK!1?7+!,Zc5KFQ>b!tD&I!%a]&KF!sd%>e!s@&J!&0FC!&4_~!&4_&!w34!2?#+w!sZ'!2>d%K!,cuAKLQ!w'0KHQ!&48?KL!vf/!&3v5KLQ!v^-L!s\&!vV9!%@K>>oQ!%DHX4<!%nh':!%DHI!,WH%!%DH3!1-Y::!%@':4:!%@';!,W_0!#`=2O!%C|61!1yI~!1y7=!1y$+!uJ+!1xb%KM!ydBN!yd4!1xH?KN!yd/!1x-5KN!yd/N!s\&J!&1R8!&6?v!&5l'!vE5H!}'1;O1Q!&4y$SKO!vEBPQKG!&3K,KHQ!&920!vE0<QKP!}'0!&4q+!&3K&KP!vE/P!s\&J!&3KKE6!|{[@!|{+>!|{K>!|{Q>!|{<>!%J$DD!,'s1!}-H!1vQy!1u~=!1uo+w!sZ'!1uQ%KQ!ya@QKG!&4t,KH!up&?;!up4!yi0!,ZNxE!#iC<!,Y?+!x$+!,Y3$SKR!|:BS!{b/!,Xt,!%an&KS!{b/S!uU%!{b3!v>3B!&84~!&84C!v>5!1s@+w!sZ'!1s4%KT!v>BU!~z0!&8B+!&4u&KU!v>/U!uU%!v>0!~x@G!~x[D!~x+B!~xKB!~xQB!~x<B!~xEI!1z-V!yZ0LQ!1rY?!,YMx!,Xw+!|r5D!yZ0BO1Q!,X+$SK!,t[AKW!|r0!,Wm+!&3{&KW!yZ/W!uU%!yZ1!&7C~!&7C$!&71'!uq5!&6w+w!sZ'!&6k$SKX!uqBY!|M0!&6n+!&6+&KY!uq/Y!uU%!uq-!|K@S!|K[H!|K+F!|KKF!|KQF!|K<F!%_GJK!&6,b!1pTx!1o~=!1oo+w!sZ'!1oQ%KZ!y>@!|-0!,W++!&7{0!,W+p!,VV+!~H5[!u=0FO1Q!,UQ$SK[!{UB\!{4/!t@$G!{41!uY%!&:V+!1gE$9O1SK]Q!,U2'SK^!,Z:2!sY2!&;1~!v49!1n5+w!sZ'?!,X_EK_QK=!v1+_!zN%!&7~5!&:`+>QK]!&;3+!{e%!&7~$K^!1eL/:QK]!+_,&9O!1eL1:!1eL'K]O!1eL/K`!|x&!1eL%9!1eL,9!1=%$K]O3SKa!%{=%K]!}N$!tv%!#M[+@f0!&8_,B!&96&:!&96-!#XW+?Q6:!&:L,!{6$!#4dQ!,X>,!&96`!&:#,!y5+!,Y/&FD!#lF'FE!#lFjV!#lF6V!%|Z9XO!,Xh~12?OAQF1!&9Q?C!#9O'!&6`$!&9Q2H!#8WC!&6A&!#8K1N!#8KD!&6aJ!#8B&!&9R7!&6q,C!%x[,Kb!td%!,YF$!&9-1Ek!sC%!&9--!1\w-@;QEp!uL8!9&$+SKcQ!1\`&!&922!&7&2!uO;Q?tQ!,U,+!1o2+B!|P$!1n{&Q1kQI>Q!&925vO3SKdQ!&921!1YO-@PQE{O3SKe!uC6!:Hz+SKfQ!1Y8'Kg!&9J3!,WP2KhO2SKiO2SKjO2SKkO2SKlO2SKmO2SKnO2SKo!&9J&I>QKo!&9J'KnQ!&9J7O!&9J-J!1W18!-=8%SKp!&9d:O!&9d-I!1Vs8!sl+q!&9~CO!#9ieL!s6,!&9~-F_O2SKr!#9{;!&9c'LO!&K?,w!sx1FYQ!1~-0Ks!#:BAtQ@sQK@!1VE-!&9]F!s^,!1US6!&9eDKdQKm!wp2!&9e2EkO!&9e,F!1TH8!x'+u!&:#'Kl!t#3!&:#+H!1TH8!sl+v!&:A'Kk!sl3!&:A+G!1TH8!sl+w!sl&OQKj!&:[2!vX,!1TH1QA0Q!1T1&!1SV-KeQKi!&:22!sl+!1S-'F[!,S;,[!&:#0F[O!&:#&IS!w%/@QO!&:#6MO!&:#5!sQ'!,Rh'pO2QIRf\!&:#5KgQKhQKf!us'S!|T0!&CTp!&CB'!|B5!&Bp+!#7S'!&BRE!wf'Z!wf,!#z]$xf?Q2ZO1SKy!uz&KxO2SKz!w2+@SQKxO3SK{!#Aw&x!w5/2]!w5+!#CT,KxQ2!#CT&2\!#CT1Kx!#CT'2!#CT0Q@=f0O6SK!%f4$ai3:2_HpB013:!#7W$f<f1Q!1Ob$j!1Ob-!tQ$!1O\&K}!$U%4O!,T7~!,T7~!,T7O212!vY%}!s+$~pB213!&:k$1Q6Lf1!{8%3!vN$!1Mw%6FQA>Q!1MWC!&4p$!&4%-!&3g4!#A,%!&8+$!%BP$!&2_Bf!1MW53n!|d&0!|de3m!#::8!1MW4!9sy%SK~O1SL0O2SL!s`'6!$,H'!&MY6!s`+L!&M\2!6~L%L!#fO/!t`-!#GL&!7B2'Q!1jRML4O3SL5!,Fz\IgO3SL6O3SL7O3SL8O3SL9O3SL:O3SL;Q4;Q!v'%<!#IL%!v4%=!#Jeh!3<\&SL>!#Jh/8!&0a1!6iz2L?!$=OA!&0a8!$dw~!$dw6!&0^$L!01`%L@!s4&!&0^23n!sJ$!&0^,L5Q7IQL:!%^?'3n!&0^%L1QL1!+Z]'L!%^&-!{AA!9{3'O2SLA!%^N,L<Q!x=bL>Q!wWD!1LX'6!&11~!&11BL!%^J+L!%^C3L!v9$BQ1m!sN'SL!-w1%!s<,!x7$D!%^-$LBQL!s+%DQ8D!s/$B!%^-%LB!%^-D!x9$!#;g%L!%]q3!w]k!&11~!&11-!&0w3iO4f2QIu!1:j-Kf7Q8mO4O4SLE!1LV~!1LVpAgQ8yO3SLF!1LK4LG!tRZ!,b9E!0l2+ZO!1K,,LH!0fi$LI!tI~!tI%2!9sz$!tI,J!1LP$LK!&4:_!1L7$LF!s}+!+{v+!1Jw~!1Jw/LM!&4=$J2!++K@D!&,40D!&,4$Z!&,9+p+02Bp+046!&42~!&42i3oQ!&4211!#B?en!s6+L!-PO&6!sn+!#Af7!#:,%SL!#L:'u!s@/SLOQ!#Af-n!#Af4n!#AfVP!$ei$LQ!&4{DLP!&4{=!#=I%I!#=I0KQL9!#<>~!#<>+!#7G5!1JuDLO4f1QFgO4SLR!#6|~!#6|ALH!1Jc$LS!sg[J!1Jc$L!0zb+!1JciLU!1Jc<6!%?M/Mp!+z3'!,V1~!,V1AL!,V1+L!,V1-LV!%l40!zn&K!zn0AIQL8!#E9/!,V1$HQ6H!&1_'!7E;$!t?%6S!#Df~!#Df7!%|6&GX!,Uz~!,Uz9H!,Uz+H!,Uz3HO2SLWQ1m!sN'SLX!#D\%!s<'9fO2SLY!#D\%WQLX!s+$YQ8D!s/$W!#D\&W!#D\D!w\$!#us&H!&1_2!wSM!&1_F!0k;=!,U<:Ap+04!$kS0!&1_~!&1_\!#;G'LQ!&<aDLP!,U<=!|b%A!#8R0AJQL7!1Gc1L!,U<%!}K9!,U<-L5QALQL6!&-P&!#<Z&1!,U<?0!,U<AACO!,U<<3n!t5,42QL2QL2fB!#Pn&!,+M,LN!#PC~!#PC?!,24-!#PC~!#PC92!#PC+2!#PC32O2SLZQ1m!sN'SL!69$%!s<,AO2SL\!~e&ZQL[!s+$\!~e$ZQLZ!~e'Z!#PCE!wi$!#PC%2!#PC~!#PCSQ!#?t-!1FS,!0@@D!0,UD!0?vO!1E6gL]!,WP<!,\T,fc!#J#/43p+044!,WP~!,WPq!#5f/_!#G:D!,WP<!#4}%L!#4}0MQIg!#35p!#WID!,QC$!,VI+a!05A,!,VA,L!sP'L^Q!1CAL!#Wx/8k!72}'GKf5!,P@-!,PBD!1AyD!,MPD!->FW!#U2$oO2SL_!6jp2L`!tcDX!#In\!,Nk]LJ!,Nk~!#XcGL_!#WW'a!,O@G!,O~<91!-;W-!1AQ1O!5<R~!5<REB^QB_!~[%f6Q1_O3SLb!,Kb,]QLbQ1m!&{~$!%Fy&lQ1_f:O2SLc!7&t&Lcf=O2Q;qQ!,M5$!7&P%GUfB!#x^&f!1A/%!,Ls'!#iC&f!7'b%!,K|m!,Kp[!s+$Y!%S^$Hf!&M%$LdQ!%[g';O!%[g$SLe!#8~6!sK,H!<L{'QHm!,Kp/A!-+q&Wp+01kp+03mp+03!,-S$p+042OE!xp$!#9K$!,KixL!,Ki%!#F$9M!#X=0OQIff!wx'!#oD'!&[j2!#Q1%O!sb1!&[j/3n!&[j%L3QL3fA!#ET&3!xy$!t,%O!#Q1~!#Q1??8!#Q1~!#Q18L3!#Q1'!s1$!#EJ03O2SLfQ1m!sN'SL!1Al%!s<+!#Q1$!1Al%LfQLg!s+$hQ8D!s/$!1Al&L!1AlE!w\$!#EJ&3!#Q1~!#Q1N!,Jl'!&W?%!#Q1~!#Q1t!&[jCLP!&[j=!|b&T!|b1UQId!|&~!|&/!1Ai-8!1Ai%8p+043!#|Q~!#|Q6!#^K1S!#4l;!&[g-L5!&[g13n!&[g-3mO1!s0,f@!&[g-!sB%!&[g/3n!&[g/!#4L~!#4L4!#9S$?O!&[g~!&[g>!v-$!&[g/!s8&!&[g4!8IU$SLi!#<$'!sc+SLj!#4o%!sC3AO2SLk!#4v%iQLj!s+$kQ8D!s/$i!#4v&i!&[gI!xJ1!&[g-!tm%!#SW~!#SWKQJ7Q!&XY,B!%o-$5O!&XY~!&XYh!#sf-LP!%Q0$Ll!&XYDLP!&XY=!}w%!&XY-L5!&XY%>!#6nGl!&XYDLP!&XY=!#3H%[!#3H0!&XY+6!#462I_!#46;!&XY-L5!1G%G!s_%!&X]'L;O3O4SLmeQLm!&X]13oQLP!&X]@!1F-'Ln!&X]/!sa$QLnO4SLoeQLoQ!&X]12!&X]$Lp!&X]=2!&X]$Lq!&X]$Lr!sG52!sG$s!&X]$Lt!sG6RO2SLu!&X]2Lv!sQ6!t_$wQ!$k\&!2bg%3SLx!%dH$LyO2SLzO2SL{!1F-$mQ:MQLrQL{p!1Ej&LtQLzp+03k!s4$vQLyp+03j!s4$x!&X]%i!&X]9!v,$!#|=+!2f/p!2eV4!2e8'A!$t,/!sZ$!2duFL|!&XZ5L!1H?&L|!&XZ5Ls!sD,!&XZ4!wo$!sD'AO2SL}!sG2w!t'-eO2SL~!sG$!&X`/M0eQM0eQ:gQL|!y_&jO3SM1eQM!6]V$!&X`H!&nC$M2Q!&>6'0!&X`&M3O2SM!%NA&!'AE';!tN$5O2SM6!sw06ZO2SM7Q1mQ6Z!si&8O2SM9!sM0AuO2SM:!st$u!&XG$M;O2SM<!t8'!&}O&!si%=O2SM>!sB&!&ow2!se%?O2SM@!t41wO2SMA!sp$w!&Y-$MBO2SMC!{O%MDO2SMEO2SM!s5$GO2SMHO2SMIO2SMJO2SMKO2SML!&Y8-!&t{~!&t{+!&X}42!#DU~!#DU5!u^~!u^/!&X}3!u^~!u^7!&X}'M!&a{$rQ:s!ur~!ur0!&X}46!xS~!xS~!xSC!&X}46!xT~!xT=vQMKQ!&X}'!~$~!~$7!&X}/X!xW~!xW~!xWCaQ;bQ!'Y9~!'Y94!&Xl'MJQ!&Xl'!xI~!xI7!&Xl0^!xJ~!xJ~!xJC!&Xl8^!~#~!~#<M4QMI!s/$2QM3!x\~!x\7!#A\'BO!&Xl/B!&E{~!&E{<!us~!us/!&Xl5!5`~$!us~!usD!x|&6QMHQ:MQIrQM5!v/~!v/-!$D<@!$Cr~!$Cr+!$CSD!$C4-!1D`hMMQ;lQ!'TN~!'TN5!x@~!x@3!&[+I!$YAD!$WKD!$VJD!$UID!$Tt,!1D9~!1D9'MN!&[/$!$TpP!$Tl<!&[/~!&[/9M9QMG!s/$7QM8!#92~!#928EA!,Z=%!$CF%!#8|~!#8|~!#8|LEA!ue~!ue@!x`&<QMF!s/$:QM;!#8n~!#8n?!1Ce,!$=6~!$=67!1C>gMO!,\`<!$=6=4!,\`~!,\`8a!xg&>QMEQ:MQI~QM=p+01l!{g~!{g8!,\`$DO!'T|~!'T|=!u~&@QMDQ:MQJ3QM?!#GU~!#GU9!#qI&!&fR-!#qX'!#5W~!#5W~!#5W>JeQ!&dU3!#GU%!us~!usC!x|&C!&DX%MAQMB!x|~!x|:;G!$gk$;GfR!#;D~!#;D~!#;D@!&dU%;H!uZ~!uZ;!,bS;!&dN:!3:A~!s8$uQ!+:qBMP!&d-$MQO2Q1mQMQ!&`o9MP!&d-$MR!sO&R!sO>@O2SMS!sO&S!&d-9MP!&d-$MT!sO&T!sx>FO2SMU!sO&U!&c49MP!&d-$MV!sO&V!&d-9MP!,d-$M!9S,%MW!sx>QO2SMX!sO&X!tr>RO2SMY!sO&Y!sx>XO2SMZ!sO&Z!sx>YO2SM!6jj$QM[!,dW@O2SM\eQM\eQ<5QMPQ!&9k^!0s`-!&dl0O3O3SM]O2SM^eQM^!&dp/!+'hy!2?q-!+'HBM_!&dS$M`eQM`Q!&dS-3!tt&!1R7~!1R7%!'TRBMa!,hK$MbQ!&cr-3QMa!&d3$Mc!s?6`O4SMd!#v@%e!,hK@!2$f~!2$f/!&au$!2$Q~!2$Q6!,dL:Ma!${:$MfQ!,dL/Mf!&a}3Ma!,dL;!w5$!,dL&!s1%!&J`3MbeQ:MQMcQM!6%I$tQ<!250~!250-!&a}$!2@-~!2@-~!2@-?!&a}$!2?v~!2?v6!y]7VO2SMg!&a}0Mg!&a},Mh!y`,!&a}:!y`$!&a}&!s1%!y`5c!y`%d!&a}A3!&a}0MiO2!w[~!w[/!&a}14O!&a}~!&a}:Mi!udl!&a}v3!&a}%!wX~!wX/AQ=B!~`~!~`~!~`C!&a}$!~`~!~`6!&a}/!y|lK!tmk!&a}-:!&a}'!&cuk!&a@~!&a@9Mg!&a@$MjO2QMh!#F}$!#5I61MQMj!&a@=!#AP$!&a@9!#6|$\!#6|+!&a@5Md!&a@6!#>@$GO4SMkeQMk!1BTX!&`x&O3SM!&Hy$!&`z7!1BI0DKQ!&`]$O3SMmQ:jQM]!,dC%6!#F2_!'5a5!1i+'CyQ!'5A4SMn!&`?54!&`?%!&`79!&`/~!&`/;AHQ!&_tCMo!1AiqK!1nB3Q!1A[:KBQ!1@W'MpQLn!&_`7!s@$O4SMqO!&_`9MlQMm!&_`+M]!%W_%Mn!,i44Mq!&_`M!'4jy!1mY'C}Q!'4JASMrQ>XQMpO1SMs!&_@>M!0+[$2kO3SM!0+P$!,i+,9!&8F4Q!&>=-5QMrQMp!,h~67!{H&5Q2!+x^-!&UE&MrQ>b!to&u!&1J&Mr!sX%>e!s@&v!&_kO!'6oy!1M?'DNQ!'6O4SMw!wA2xQ!w90!vt5:!vtB6QMx!vt:!<Sb%46!vt:xQ!vl-x!ss&v!&_ySDd!&@]Z!;2f'4!;2fJ4!;2fED^!$P#0!&@m-!;2Z;4!;2ZEDbO!&@dT!&k/~!&k/+!1F|'D_Q!&jgBMy!z24!&jB?My!yv/!&jB5My!y_/y!s\&!y_3SMz!v$0!&i|y!,wN'H^Q!&i\BM{QMs!&_W,!}4+2mQH`!}'>9QM{!v3/!&ig,!&_b&M{!v3/{!s\&v!&_bKHc!|d+!,u:-!,tx4!,tV$!,t<$!{:2!;3F6!,t,I!&h,~!zf$!wv'DoQ!&geBM|QMs!&]f,!wm+?;!,rDB!u:%!&fzy!,uh'HnQ!&fZBM}!yF0!&f&+!&,&&M}!yF/}!u5%!yF3!uv3B!5[XB!uv%!1B3y!1A|'D!#FK&!5^R+w!sZ'!5^4$!v;B~!v;/!,ud,!&]C&M~!v;/~!uR%!v;0!|Y@r!|Y,!,tY,!,t?4!,t+$!,sj$!|Y2!;4X6!,s^I!wx0L!&eX@!,sN~!,sN-HyQ!&axBN0!zp0!&ax+!&[D&N0!w[-N0!u5%!w[1!uQ/!,ro~1^Q!,r`'H!#Fx&!5U]+w!sZ'??!zKEN1!un/!,r_,!&[A&N1!un/1!uR%!un-!zI@~!&Hp+!,qT,!,q:4!,q#$I!#@86!;3{6!,peI!&bd~!&bd-!1<N'ECQ!&bDBN2!w6$SN3!vB,!w9'!&Y?0!&any!,qy'I7Q!&aNBN4!xj/4p+04D!xj1!yL%!,pm+=QK]!1,b%E!1,b&!sS&SN5!,j-2!s^/!uq/!19u~!wn$!s8'!5Rv+w!sZ'?!#:y3!v666!&X|,N6!ud%!&X|5!1:>+>!v6,F!v62!{:%!&Y1$N5QK`Q!&Wy7!&\I,@f0!&\s+!vp$!&Wy3!&`,,?Q6:Q!18^'!tP%!,teRp+04!19u$!&Wy`J!st-!x2'!&Wy&?_O!&Wy&?`!&WyjS!&Wy6SO!&Wy8U!&Wy~!&Wy%!w@RJQEbQ?[O<!&XW>?u!#QIZMf0QF0!#Q:7F2!#Q-=F5!#Q%1F7!#Pu7K!#7c'SN7!#Px;!1%<2!#8'B!10\8oQ!&Y-&!&`?Rf0QEg!u{%!10G:JO1O1SN!;\#%!,kzC!sU&9O1SN:!vI/!10A-!sK&;!vX8J!#;=+!&ZH:!&OS%!&n>LQ?hQ!&ZQ+!#R8+B!&c{/!v`VK!sd$K!~;%!#X%,SN!vs%!10U9!<do%SN=Q1!10RE!5Pm$N>O1SN?O3SN@!sQ-!10R,!s}+A!vv6!<eq+SNB!&[~+NC!&[~2!v|%!<ew5SNDO2SNEO2SNFO2SNGO2SNHO2SNIO2SNJO2SNK!&\/&N<QNK!&\/'NJQ!&\/7L!&\/-GQ@`Q!&[m<L!&[m-FQ@bQ!&[SE!5V6p!5Uc'N!$3R&!,nA8!5V?%!s\'k!#<[/IO1Q!5UQFNLQ@sQMo!1/c$N!,mG%!&[@G!sa,gO2SNN!sa%!&[CON=QN!,mC0L!&[C3N8O!&[C,CQ@GQ!&[%,NH!se3!&[%+EQ@JQ!&Zg,NG!sR3!&Zg+DQ@LQ!&ZM&N@QNF!&ZM2!ue,TO2SNO!ue$N?!,n5+N?O2O6QN!%Gb$=QN:!u=/F!#?4'!sU':!,n55NAQNE!&[%2!tH+A3O2SNP!w/&!,n@%?lO2O1SNQ!&[<+NQ!&[<0NQO!5/&<J!&Jo&NRO2SNSO!5/,/F7O!&[^6JO!&[^4!sQ+!&[^&N;O2QNSfY!&[^5NCQNDQNB!&[^8M!|_fJ!s6,!&I]-Ee!|A+N9!|n@J!|n0!&eL'!s=$!|z0!t8,NR!&6YM!ye'ZO2SNT!xC$KxQKyQKzO6QK{Q!&Zn&p!&Zh$!&Z>~!&Z>~!&Z>d!1/O-!%pf{!$n55!1-?A5!s6:8k!%o}2!&IE-2!sr;hO4!%p]R!1-HD!1,WD!%q#D!,%h<!1,;]LH!1,;^LJ!%pfG!41PE!t-9Fl!%oS0!1&{0!$rCa!$r75i3;4__p5!{R$;!zUCpQFqQB!=>}$l!%nQ%!1&p'`!1&p'`!0<U&B`!40i$!s0$@O!%nF&!;=}%NU!s6,cO3SNV!#G8%1]QNU!0;{+9!0;{$N!7wb%]Q!41T-!1&wZ!s+/!%nkB!%n_5pB113;f0QLdQ!%nH'!1':2!#o#+!%nK+!%n>$p!>;A&!%nA+!%n<,p+044O!,{5$!$9y$!%nAl!1'@$f!1'@5!,sD$!1'@70QL|O3SNW!1'@b!1'/'FyQIfO3SNXO3SNYO3SNZO3SN[O3SN\O3SN]O3SN^O3SN_Q!5,i$L}Q!%LH$!5,^5L|!&_{/NWQ7IQN^!3};/!5,^8A]QA^Q!5&'1AbQAdQ!5$D~!5$D@QLMQ9>Q!4uQ~!4uQuM!&Nq%N`!&NqDMP!4rh@L|!&Nq/NWQ7KQN!51c~!51c-LUQ9[Q!4n,~!4n,AL|!&JK+|!&JK,NaO!4,v2L|!&JK/NWQAIQN\Q!4bvHN`!&B9DMP!4bv@L|!&B9/NWQAJQN[!0pO1L|!&B9$!u99!&B9-NWQALQNZ!$\P2!4a]MB?QBAQ!4^L1BEQBGQ!4\e~!4\e@QL]QBOQ!4Ur~!4UrzN`!&9hDMP!4Ur@L|!&9h/NWQAMQNY!1PQ~!1PQ,!s%/!&9k2!0j7$1O2Q!:ER'SNb!sM:zO2SNcQ!0j/+Nd!sP3!0jY'Nc!0k-/N!1Q'&!t'+!sb+!sAl!s/~!s/~!s/E!ui5e!sA4!s\\!0j#~!0j#L!#NR&8!sA'lf8!#O698h!&@['!sb3!:/M$8O2!4]72!#O=D!0iBD!0hND!0h2f!&@gf!%A\f!&@/[La!&>t0!sdQBZ!4]\:=O!+kh-!0fW6O!%CNgi3<4__x!sX$3<!#PK:!#6jGGQQGRQGSQGTQNU!&@$/NU!%5>$f!<]G'!#Pd$=O2SNf!#PI&Nff@O2Q9:!sG,>O2SNgf!&~0%NgfE!#Pj'!;34%Nh!s6&>!#Pj%!82[%QNi!0f72@!0f7:Nh!#Q:+?!0f7-?!0f75>f?O!0f7|!#QdN!&AQ,3<!#Qv:!1V%$!%6a'=O!%6a%!&AI;=O1QBc!#ci%=!0fT,!4\:1!0fE$F!4\@7!#R<,p+!4p;'!#@H$!#RFr!#EP2K!#EP<M!#?z/FwQNX!0fL-!#Q,'!0fL5!sg$!0fL-NW!#R9$f!0fL,L~!sg&!0fL5!sg%y!#LW0TQIeQ!4U$HN`!&:=DMP!4U$@L|!&:=/NW!&:=%!4RA1L|!&7Y$!#KI9U!sh0!,lB10!&7Y/oO1!s0,!&cG'!sB-!,lB00!&7Y/!5:l~!5:l5!tP$A!&7Y~!&7Y@o!&7Y3o!&7Y:o!#P0$j!~5+!sc+SNk!#6%%!sC3AO2SNl!&7Y$NjQN!sI$NlQ8D!s/$j!&7Y%Nj!&7YJ!xJ0!&7Y/o!&7Y4!#NF~!#NF>!&7Y0!4$F%!&oxH!#Yd~!#YdTVO2SNm!&7YDM!&7Y>!}w%!&7Y-NW!&7Y%!4WPGNm!&7YDMP!4WP@L|!&7Y/NW!&7Y-8!#462I_!#46;!&7Y-NW!0`bJ!sa$!&7['N_O3O4SNneQNn!4W^4M!&7[A!0`3'N!4Vc3MPQNoO4SNpeQNpQ!4SO7M_!4PV>M_!4PV>M_!4PV>M_!,d05!4PS'M_!,d09NqeQNqeQ:gQM_p+!4PP'NreQNrQ!&2N=!4Oy$!4Oc$!4O3$!4NL$!4N61!}=%!'F-$Ns!#?|+2!&0s&NtO2SNuQCKO2SNvO2SNwO2SNxO2SNyO2SNzO2SN{O2SN|O2SN}O2Q!4Hs'N}Q!4CN'N|Q!4>4'N{Q!48Y'NzQ!42d'NyQ!42d~!42d4Q!%j;$!4/u~!4/u~!4/u>QMNQ;rQ!4'>~!4'>=NxQ!3}e'NwQ!3}e~!3}e4QMOQCdQ!3xk~!3xkBNvQ!3ut$!|J$!s/$sQNt!3ut~!3ut8!#<W'!%Zg-!#<f'!%Tz~!%Tz4!us~!us-!%Zg6D!%Zg,!us~!us>O4Q!3vA6!%U94Ma!%S`$N!8oM%N!8oM:Ma!%S`$O!8oM%O0!sO>@O2!$M|$1mQO1!%S`:a!%S`$!sB%mQO2!sx>FO2S!$_L$mQO3!%Ql:a!%S`$O4!sO&4!%S`:a!%S`$!=,r$mQO5!sx>QO2SO6!sO&6!tr>RO2SO7!sO&7!sx>XO2SO8!sO&8!sx>YO2SO!5F@%O9!%S`CO:eQO:!%S`$aQM]O2SO;eQO;!3sp7Mn!$8<0<!xM$<eQO<Q!3r,0Mr!%On$O=Q!3oG0Mr!%On$O>!s?6`O4SO?!%On$O@O2Q!3iD4Mr!#y?$OA!%Lv0OA!%Lv4r!%Lv;!to%!%Lv&r!%Lv7O=eQ:MQO>QO@Q!3cW4Mr!#H2$O!3cW1O!3cW-OC!tZ,!3cW<Mr!%Gp+r!%Gp7O>!tZ%?Q4FQ!3UO4O!3UO%ODO2QO!3UO@OD!3UO?Mr!3UO=Mr!%9k+r!%9k7O?!3UO8Mr!%9k$OEeQOE!%9k=MlO3SOFQ!%8o18QMw!3RD:MpQNo!%3~:NoO4SO!7bA%!%3~4!t8%!%3~5w!%3~4OG!3MW~!3MWH!3MH'DVQ!+t74!$Lv0OH!%$W4!3LF>OH!%$W/!3L+4OH!$f\,O!+u;%!%2vEM!>W=$!3GlB!$]%&!3F}-!3Fc4!3FA$!3F#$!$TY19O!$lh4!3F#~!3F#\D!$R8&>!+GA09O1Q!7f]$!xIBI!xI4!3E~?OI!$y8/!3E~4OI!xI/I!s\%!xI4!vB&!%#W$!%+F/!3Cg?M|!tL0!3Cg4M|!$z^-|!s\&!%+;L?3!yS,!3Bx,!3B^4!3BK$!3B1$!yS2!>OM6!3B<LM~!%&b3!3@$~!3@$ID{Q!+cPASOJ!$wu/!3?n4OJ!y0/J!u5%!%&W;!3?T~!3?T7!+d+'!3>r'E2Q!+cdBOK!uk/!3=Z5OK!uk/!/w:$!%&/L?J!zM+!3<k-!3<Q4!3<>$!3;|$!zM2!>RH6!3;|LMtQ!3;n~!3;nIE!%#H&!7QX+!uR+!7QL$!wmBL!zZ0!3;y4OL!wm/L!uR%!%&A3!$|$'!3885N2!$zO-!v<$C!%$;J?Y!xU,!37I,!37/4!36e$!36K$!xU2!>SK6!36BTN6!vG0!34T~!34T>EQQ!+ZoASOM!wx/Mp+04F!$~_5!339/K]!$z++SON!+XP2!33d~!33d+!+[^'!33#'EZQ!+[>BOO!$~5,OOp+!31l8!31R/!+[6-!y#%!$~$$ON!$~$2!30r$:!30r;:Q!30b1EcQEfQ!3'6@Ei!{;,!3&<,!3%w4!3%R$!3%5$Kc!z|-!3$j[!+Q<'!3#x,!3#[4!3#6$!2~q$Kf!$uB+!2~NW:!2~N0!2}[-!2}>4!2|q$!2|T$N7!$ri+OPQF:O2SOQO2SORO2SOSO2SOTO2SOUO2SOVO2SOW!2|4,OW!$r@'OVQ!$r@1!2|#0!$r66!2{r0!$r+E!2{rp!2{A4!2z{'!2zl+w!sZ'!2zNFOXQ!$q^OOXQ!$qSWF3QOU!vc'NQ!2ym,!$q6,OT!sH'!2y`/!$q+,OS!sH'!2yS/!$pz&F6QOR!$pz2OXQ!$po%!2yH$!2y=&!2xd1OQ!$p92OXQ!$p-%!2xI$FWO6QFXQ!2vX-!zA$!zS$!$n96!+TGp!+T5'E!4O@@!2ws%Q!+SlAQ!$m>~!$m>~!$m>~!$m>+!/]M+p!/]FGp!/]?I=3Hpn!sS$=!sS$10212`120!sU6!/1E$0!#AB>!#6R%p+03!?P^%3!?P^83!?P^`3!?P^'3!?P^J3!?P^M3!?P^@3!?P^066O!<N<B!?PLWei3>3A!=='$3>i3?2HO!s2$?i3@3Hs!y?$3@i3A4Hlfm!s4$Ai3B4RD7!s[%Bi3C3C!s3&!z$$38i3D3C32!s3$Di3E3C0!y|$3E!s+-1i3F3C!<al$3F!s+$0i3G2U!tO%Gi3H4UPB!6w$$Hi3I4UST!6w&$Ii3J3US!s3%Ji3K3FRI!s3$Ki3L3Pz!6w>$Li3M3Pza!s3$Mi3N3Pin!s3$Ni3O5Pstr!uH%Oi3P2PS!s2$Pi3Q3MO!s?%Qi3R1T!s1$Ri3S3MZ!s>%S!s9'T3_H9!{B$Ti3U3HGR!s3$Ui3V3_H!$EP$V!}U7!}{/i3W3_H7!sS$W!sSEX3_H6!sS$X!sSEY3_H!$o~$Y!sSC!sF+0!ss;Z3_H!/iC$Z!sSE[3_H3!sS$[!sSE\3_H!#3}$\!sSE]3_H1!sS$]!uwE^3_H!s3$3^!sSC!sL$:!sL?2!sy$_3Hfl!xp$_i3`3HIN!s`$`i3a4HOUT!s4$a!u>Eb5H!zA%013b!u@Ec3HP!#6s$c!sSEd3HHD!sS$d!sSEe3HPV!sS$e!sSEf2HW!sR$f!sREg2HS!sR$g!sREh3Hsp!sS$h!sS=i3i2R!#33$ii3j2Ch!s2$ji3k2Cp!s2$ki3l2Cw!s2$li3m3Hol!s}$mi3n4Hao!x|%n!wfEo4Eout!sT$o!sTEp3Ei!#;,$p!ucEq2Lh!sR$q!sREr2L!v6%r!sREs2Lw!sR$s!{,Et2HC!sR$!uY%[i3u2MF!s2$u!|9H\!sLH!}ZFv3HR!tY%v!sSC!wNC!sl$^!sLH:!xBEw2Zs!sR$w!sxHj!v/Hk!sLHl!x/C!v{%i3x2MP!s2$x!w/Ey2M!}F%y!tRH!#60Ci3z3Hpb!sS$z!syH:!syE{3Har!sS${!sSE|3Hsc!sS$!9/x%!#GR8!{X%}4El!=4Z$3}i3~3Eh!s3%~!xxD403Ew!sS$40!sS=i413HS3!sM$1i423HRZ!s3$2!t/E32HB!sR$3!u>+0!u>:443Hlf!sS$!;za$~i454Hni1!s:$5i464Hni!t%$4!#>h$7i473Hao!s9$!;{n$}i483Hs!~[$4!$_<$|i493H!#^4$49i4:2H!t5%:i4;3P1!uP%;i4<3P1!t;%<i4=3P1!sY%=i4>2P2!s2$>i4?2P!s~$4?i4@3HDI!s3$@i4A1X!s1$A!tD$Qi4B2m!su%Bi4C4reg!w1%Co").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma pend0_blk : forall regs m X,
  HREGS regs -> getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 12 = zw (ds_last_flush X) -> getr regs 11 = zw flush ->
  (cs_avail_in (ds_strm X) = 0 -> flush = 4) -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  - 2 ^ 30 <= ds_last_flush X < 2 ^ 30 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m X HRG P14 P12 P11 Hai4 Hai Hlf. open_min. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - pose proof (Hai4 Hz) as Ef. rewrite Hz in P14.
    rewrite <- zw_mod in P12.
    pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 64) ltac:(lia)) as Hlb.
    run_open_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
      [true; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    1: apply rank_chk1; exact Hlf.
    1: apply rank_chk2; exact Hlf.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (14, EVar 36%nat)] 4%nat
      [false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fpret_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_status X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x110)) : word) m s6u_rom)
           (mkst R (Defl6_2_free.avail_pc X ((waddr! (AddrU.f_deflate + 0xf1c)) : word) ((waddr! (AddrU.f_deflate + 0x150)) : word)) m s6u_rom)
    /\ HREGS R
    /\ (cs_avail_out (ds_strm X) <> 0 -> getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 13 = zw (ds_status X))
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hav Hst. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) C32. sc_cell Hsc ds6u_status C8.
  unfold Defl6_2_free.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in C32.
    run 6%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 10%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 32); (37%nat, 2 ^ 31)] [cs_avail_out (ds_strm X); ds_status X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma d42_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 42 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x174)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 42)] 4%nat
    [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d113_blk : forall regs m,
  HREGS regs -> getr regs 13 = zw 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = zw 113
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_min. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 113)] 8%nat
    [false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma d666_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 666 -> getr regs 10 = zw strm -> cs_avail_in (ds_strm X) = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xe3c)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 11 = getr regs 11 /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hai. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_in) C8. rewrite Hai in C8.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 666); (10, EVar 35%nat)] 12%nat
    [false; false; true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
